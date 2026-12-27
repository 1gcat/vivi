#[allow(dead_code)]
#[path = "../i18n_po.rs"]
mod i18n_po;

use rspolib::pofile;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write as _;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use walkdir::WalkDir;

const TR_FUNCS: &[&str] = &[
    "tr",
    "tr_ctx",
    "tr_n",
    "tr_n_ctx",
    "tr_fmt",
    "tr_fmt_ctx",
    "tr1",
    "tr_mark",
];

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct EntryKey {
    msgctxt: Option<String>,
    msgid: String,
}

impl EntryKey {
    fn new(msgctxt: Option<String>, msgid: String) -> Self {
        let msgctxt = msgctxt.filter(|c| !c.is_empty());
        Self { msgctxt, msgid }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ExtractedEntry {
    msgctxt: Option<String>,
    msgid: String,
    msgid_plural: Option<String>,
    occurrences: Vec<(String, usize)>,
}

#[derive(Debug, Clone)]
struct PoRecord {
    msgctxt: Option<String>,
    msgid: String,
    msgid_plural: Option<String>,
    msgstr: Option<String>,
    msgstr_plural: Vec<String>,
    obsolete: bool,
    comment: Option<String>,
    tcomment: Option<String>,
    flags: Vec<String>,
    previous_msgctxt: Option<String>,
    previous_msgid: Option<String>,
    previous_msgid_plural: Option<String>,
}

fn record_entry(
    entries: &mut BTreeMap<EntryKey, ExtractedEntry>,
    msgctxt: Option<String>,
    msgid: String,
    msgid_plural: Option<String>,
    rel_path: &str,
    line: usize,
) {
    if msgid.is_empty() {
        return;
    }
    let msgctxt = msgctxt.filter(|c| !c.is_empty());
    let key = EntryKey::new(msgctxt.clone(), msgid.clone());
    let occ = (normalize_slashes(rel_path), line);
    let slot = entries.entry(key).or_insert_with(|| ExtractedEntry {
        msgctxt,
        msgid,
        msgid_plural: msgid_plural.clone(),
        occurrences: Vec::new(),
    });
    if slot.msgid_plural.is_none() && msgid_plural.is_some() {
        slot.msgid_plural = msgid_plural;
    }
    if !slot.occurrences.contains(&occ) {
        slot.occurrences.push(occ);
    }
}

fn normalize_slashes(path: &str) -> String {
    path.replace('\\', "/")
}

fn rel_forward_slash(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    normalize_slashes(&rel.to_string_lossy())
}

fn is_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

fn is_ident_continue(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

// ---------------------------------------------------------------------------
// Rust lexer & extractor
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum RustTok {
    Ident(String),
    Str(String),
    ByteStr,
    CharLit,
    Lifetime,
    ColonColon,
    Dot,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Semi,
    Hash,
    Eq,
    Colon,
    Other(char),
}

struct RustLexer<'a> {
    src: &'a str,
    pos: usize,
    line: usize,
}

impl<'a> RustLexer<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            line: 1,
        }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn peek_str(&self, s: &str) -> bool {
        self.src[self.pos..].starts_with(s)
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
        }
        Some(ch)
    }

    fn skip_ws_and_comments(&mut self) {
        loop {
            while let Some(ch) = self.peek() {
                if ch.is_whitespace() {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.peek_str("//") {
                while let Some(ch) = self.bump() {
                    if ch == '\n' {
                        break;
                    }
                }
                continue;
            }
            if self.peek_str("/*") {
                self.bump();
                self.bump();
                let mut depth = 1usize;
                while depth > 0 {
                    if self.peek_str("/*") {
                        self.bump();
                        self.bump();
                        depth += 1;
                    } else if self.peek_str("*/") {
                        self.bump();
                        self.bump();
                        depth -= 1;
                    } else if self.bump().is_none() {
                        break;
                    }
                }
                continue;
            }
            break;
        }
    }

    fn parse_escape(&mut self) -> Option<char> {
        let esc = self.bump()?;
        match esc {
            '\\' => Some('\\'),
            '"' => Some('"'),
            '\'' => Some('\''),
            'n' => Some('\n'),
            'r' => Some('\r'),
            't' => Some('\t'),
            '0' => Some('\0'),
            'x' => {
                let mut val = 0u32;
                for _ in 0..2 {
                    let h = self.bump()?.to_digit(16)?;
                    val = (val << 4) | h;
                }
                char::from_u32(val)
            }
            'u' => {
                if self.bump()? != '{' {
                    return None;
                }
                let mut val = 0u32;
                let mut any = false;
                while let Some(ch) = self.bump() {
                    if ch == '}' {
                        return if any { char::from_u32(val) } else { None };
                    }
                    if ch == '_' {
                        continue;
                    }
                    let d = ch.to_digit(16)?;
                    val = (val << 4) | d;
                    any = true;
                }
                None
            }
            '\n' => {
                self.skip_string_continuation_ws();
                None
            }
            '\r' => {
                if self.peek() == Some('\n') {
                    self.bump();
                }
                self.skip_string_continuation_ws();
                None
            }
            other => Some(other),
        }
    }

    fn skip_string_continuation_ws(&mut self) {
        while let Some(ch) = self.peek() {
            if ch.is_whitespace() {
                self.bump();
            } else {
                break;
            }
        }
    }

    fn parse_regular_string(&mut self) -> Option<String> {
        if self.bump() != Some('"') {
            return None;
        }
        let mut out = String::new();
        while let Some(ch) = self.bump() {
            match ch {
                '"' => return Some(out),
                '\\' => {
                    if let Some(decoded) = self.parse_escape() {
                        out.push(decoded);
                    }
                }
                other => out.push(other),
            }
        }
        None
    }

    fn try_parse_raw_string(&mut self, prefix_len: usize) -> Option<String> {
        let saved_pos = self.pos;
        let saved_line = self.line;
        self.pos += prefix_len;
        let mut hashes = 0usize;
        while self.peek() == Some('#') {
            self.bump();
            hashes += 1;
        }
        if self.peek() != Some('"') {
            self.pos = saved_pos;
            self.line = saved_line;
            return None;
        }
        self.bump();
        let start = self.pos;
        while let Some(ch) = self.bump() {
            if ch == '"' {
                let after_quote = self.pos;
                let mut matched = 0usize;
                while matched < hashes && self.peek() == Some('#') {
                    self.bump();
                    matched += 1;
                }
                if matched == hashes {
                    return Some(self.src[start..after_quote - 1].to_string());
                }
            }
        }
        None
    }

    fn try_parse_char_literal(&mut self) -> bool {
        let saved_pos = self.pos;
        let saved_line = self.line;
        if self.bump() != Some('\'') {
            return false;
        }
        match self.bump() {
            Some('\\') => {
                let _ = self.parse_escape();
            }
            Some('\'') | None => {
                self.pos = saved_pos;
                self.line = saved_line;
                return false;
            }
            Some(_) => {}
        }
        if self.peek() == Some('\'') {
            self.bump();
            true
        } else {
            self.pos = saved_pos;
            self.line = saved_line;
            false
        }
    }

    fn next_token(&mut self) -> Option<(RustTok, usize)> {
        self.skip_ws_and_comments();
        let line = self.line;
        let ch = self.peek()?;

        if ch == '"' {
            let s = self.parse_regular_string()?;
            return Some((RustTok::Str(s), line));
        }

        if ch == '\'' {
            if self.try_parse_char_literal() {
                return Some((RustTok::CharLit, line));
            }
            self.bump();
            while let Some(c) = self.peek() {
                if is_ident_continue(c) {
                    self.bump();
                } else {
                    break;
                }
            }
            return Some((RustTok::Lifetime, line));
        }

        if is_ident_start(ch) {
            if self.peek_str("br#") || self.peek_str("br\"") {
                if self.try_parse_raw_string(2).is_some() {
                    return Some((RustTok::ByteStr, line));
                }
            } else if self.peek_str("r#") || self.peek_str("r\"") {
                if let Some(s) = self.try_parse_raw_string(1) {
                    return Some((RustTok::Str(s), line));
                }
            } else if self.peek_str("b\"") {
                self.bump();
                let _ = self.parse_regular_string();
                return Some((RustTok::ByteStr, line));
            } else if self.peek_str("b'") {
                self.bump();
                let _ = self.try_parse_char_literal();
                return Some((RustTok::CharLit, line));
            }
            let start = self.pos;
            self.bump();
            while let Some(c) = self.peek() {
                if is_ident_continue(c) {
                    self.bump();
                } else {
                    break;
                }
            }
            return Some((RustTok::Ident(self.src[start..self.pos].to_string()), line));
        }

        if self.peek_str("::") {
            self.bump();
            self.bump();
            return Some((RustTok::ColonColon, line));
        }

        self.bump();
        let tok = match ch {
            '.' => RustTok::Dot,
            '(' => RustTok::LParen,
            ')' => RustTok::RParen,
            '[' => RustTok::LBracket,
            ']' => RustTok::RBracket,
            '{' => RustTok::LBrace,
            '}' => RustTok::RBrace,
            ',' => RustTok::Comma,
            ';' => RustTok::Semi,
            '#' => RustTok::Hash,
            '=' => RustTok::Eq,
            ':' => RustTok::Colon,
            other => RustTok::Other(other),
        };
        Some((tok, line))
    }
}

fn tokenize_rust(source: &str) -> Vec<(RustTok, usize)> {
    let mut lex = RustLexer::new(source);
    let mut tokens = Vec::new();
    while let Some(tok) = lex.next_token() {
        tokens.push(tok);
    }
    tokens
}

fn is_cfg_test_attr(tokens: &[(RustTok, usize)], start: usize) -> (bool, usize) {
    // Expects tokens[start] == Hash and tokens[start + 1] == LBracket.
    if start + 1 >= tokens.len() || tokens[start + 1].0 != RustTok::LBracket {
        return (false, start + 1);
    }
    let mut i = start + 2;
    let mut depth = 1usize;
    while i < tokens.len() && depth > 0 {
        match tokens[i].0 {
            RustTok::LBracket => depth += 1,
            RustTok::RBracket => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    let inner = &tokens[start + 2..i.saturating_sub(1)];
    let is_cfg_test = inner.len() == 4
        && matches!(&inner[0].0, RustTok::Ident(s) if s == "cfg")
        && inner[1].0 == RustTok::LParen
        && matches!(&inner[2].0, RustTok::Ident(s) if s == "test")
        && inner[3].0 == RustTok::RParen;
    (is_cfg_test, i)
}

fn skip_rust_item(tokens: &[(RustTok, usize)], mut i: usize) -> usize {
    // Skip any additional outer attributes before the item itself.
    while i + 1 < tokens.len()
        && tokens[i].0 == RustTok::Hash
        && tokens[i + 1].0 == RustTok::LBracket
    {
        let (_, next) = is_cfg_test_attr(tokens, i);
        i = next;
    }
    let mut paren = 0usize;
    let mut bracket = 0usize;
    while i < tokens.len() {
        match tokens[i].0 {
            RustTok::LParen => paren += 1,
            RustTok::RParen => paren = paren.saturating_sub(1),
            RustTok::LBracket => bracket += 1,
            RustTok::RBracket => bracket = bracket.saturating_sub(1),
            RustTok::Semi if paren == 0 && bracket == 0 => return i + 1,
            RustTok::LBrace if paren == 0 && bracket == 0 => {
                let mut brace = 1usize;
                i += 1;
                while i < tokens.len() && brace > 0 {
                    match tokens[i].0 {
                        RustTok::LBrace => brace += 1,
                        RustTok::RBrace => brace -= 1,
                        _ => {}
                    }
                    i += 1;
                }
                return i;
            }
            _ => {}
        }
        i += 1;
    }
    i
}

fn parse_leading_str_args(
    tokens: &[(RustTok, usize)],
    lparen_idx: usize,
    count: usize,
) -> Option<Vec<String>> {
    let mut args = Vec::with_capacity(count);
    let mut i = lparen_idx + 1;
    for arg_idx in 0..count {
        match tokens.get(i)?.0 {
            RustTok::Str(ref s) => {
                args.push(s.clone());
                i += 1;
            }
            _ => return None,
        }
        if arg_idx + 1 < count {
            if tokens.get(i)?.0 != RustTok::Comma {
                return None;
            }
            i += 1;
        }
    }
    Some(args)
}

fn extract_rust_source(
    source: &str,
    rel_path: &str,
    entries: &mut BTreeMap<EntryKey, ExtractedEntry>,
) {
    let tokens = tokenize_rust(source);
    let mut scopes: Vec<HashSet<String>> = vec![HashSet::new()];
    let mut i = 0usize;

    while i < tokens.len() {
        // Skip `#[cfg(test)]` items so test fixtures never pollute `vivi.pot`.
        if tokens[i].0 == RustTok::Hash
            && tokens
                .get(i + 1)
                .is_some_and(|(t, _)| *t == RustTok::LBracket)
        {
            let (is_test, next) = is_cfg_test_attr(&tokens, i);
            if is_test {
                i = skip_rust_item(&tokens, next);
                continue;
            }
            i = next;
            continue;
        }

        match &tokens[i].0 {
            RustTok::LBrace => {
                scopes.push(HashSet::new());
            }
            RustTok::RBrace => {
                if scopes.len() > 1 {
                    scopes.pop();
                }
            }
            RustTok::Ident(kw) if kw == "let" => {
                let mut j = i + 1;
                if matches!(tokens.get(j), Some((RustTok::Ident(m), _)) if m == "mut") {
                    j += 1;
                }
                if let Some((RustTok::Ident(name), _)) = tokens.get(j) {
                    if TR_FUNCS.contains(&name.as_str())
                        && matches!(tokens.get(j + 1), Some((RustTok::Eq | RustTok::Colon, _)))
                    {
                        if let Some(scope) = scopes.last_mut() {
                            scope.insert(name.clone());
                        }
                    }
                }
            }
            RustTok::Ident(name)
                if TR_FUNCS.contains(&name.as_str())
                    && tokens
                        .get(i + 1)
                        .is_some_and(|(t, _)| *t == RustTok::LParen) =>
            {
                let line = tokens[i].1;
                let prev = i.checked_sub(1).map(|idx| &tokens[idx].0);
                let allowed = match prev {
                    Some(RustTok::Dot) => false,
                    Some(RustTok::Ident(kw)) if kw == "fn" => false,
                    Some(RustTok::ColonColon) => {
                        i >= 2 && matches!(&tokens[i - 2].0, RustTok::Ident(m) if m == "i18n")
                    }
                    _ => !scopes.iter().any(|s| s.contains(name)),
                };
                if allowed {
                    match name.as_str() {
                        "tr" | "tr1" | "tr_fmt" | "tr_mark" => {
                            if let Some(args) = parse_leading_str_args(&tokens, i + 1, 1) {
                                record_entry(entries, None, args[0].clone(), None, rel_path, line);
                            }
                        }
                        "tr_ctx" | "tr_fmt_ctx" => {
                            if let Some(args) = parse_leading_str_args(&tokens, i + 1, 2) {
                                record_entry(
                                    entries,
                                    Some(args[0].clone()),
                                    args[1].clone(),
                                    None,
                                    rel_path,
                                    line,
                                );
                            }
                        }
                        "tr_n" => {
                            if let Some(args) = parse_leading_str_args(&tokens, i + 1, 2) {
                                record_entry(
                                    entries,
                                    None,
                                    args[0].clone(),
                                    Some(args[1].clone()),
                                    rel_path,
                                    line,
                                );
                            }
                        }
                        "tr_n_ctx" => {
                            if let Some(args) = parse_leading_str_args(&tokens, i + 1, 3) {
                                record_entry(
                                    entries,
                                    Some(args[0].clone()),
                                    args[1].clone(),
                                    Some(args[2].clone()),
                                    rel_path,
                                    line,
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
}

// ---------------------------------------------------------------------------
// Slint `@tr(...)` extractor (with optional `slint-tr-extractor` integration)
// ---------------------------------------------------------------------------

struct SlintCursor<'a> {
    src: &'a str,
    pos: usize,
    line: usize,
}

impl<'a> SlintCursor<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            line: 1,
        }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn peek_str(&self, s: &str) -> bool {
        self.src[self.pos..].starts_with(s)
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
        }
        Some(ch)
    }

    fn skip_ws_and_comments(&mut self) {
        loop {
            while let Some(ch) = self.peek() {
                if ch.is_whitespace() {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.peek_str("//") {
                while let Some(ch) = self.bump() {
                    if ch == '\n' {
                        break;
                    }
                }
                continue;
            }
            if self.peek_str("/*") {
                self.bump();
                self.bump();
                while let Some(ch) = self.bump() {
                    if ch == '*' && self.peek() == Some('/') {
                        self.bump();
                        break;
                    }
                }
                continue;
            }
            break;
        }
    }

    fn parse_string(&mut self) -> Option<String> {
        if self.bump() != Some('"') {
            return None;
        }
        let mut out = String::new();
        while let Some(ch) = self.bump() {
            match ch {
                '"' => return Some(out),
                '\\' => {
                    let esc = self.bump()?;
                    match esc {
                        '\\' => out.push('\\'),
                        '"' => out.push('"'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            if self.bump()? != '{' {
                                return None;
                            }
                            let mut val = 0u32;
                            let mut any = false;
                            while let Some(c) = self.bump() {
                                if c == '}' {
                                    break;
                                }
                                let d = c.to_digit(16)?;
                                val = (val << 4) | d;
                                any = true;
                            }
                            if any {
                                if let Some(decoded) = char::from_u32(val) {
                                    out.push(decoded);
                                }
                            }
                        }
                        '\n' => {}
                        '\r' => {
                            if self.peek() == Some('\n') {
                                self.bump();
                            }
                        }
                        other => out.push(other),
                    }
                }
                other => out.push(other),
            }
        }
        None
    }
}

fn extract_slint_source(
    source: &str,
    rel_path: &str,
    entries: &mut BTreeMap<EntryKey, ExtractedEntry>,
) {
    let mut cur = SlintCursor::new(source);
    loop {
        cur.skip_ws_and_comments();
        let Some(ch) = cur.peek() else {
            break;
        };
        if ch == '"' {
            let _ = cur.parse_string();
            continue;
        }
        if ch == '@' && cur.peek_str("@tr") {
            let call_line = cur.line;
            let after_tr = cur.pos + 3;
            let next_after_tr = cur.src[after_tr..].chars().next();
            let valid_boundary = !matches!(
                next_after_tr,
                Some(c) if c.is_ascii_alphanumeric() || c == '_' || c == '-'
            );
            if valid_boundary {
                let mut probe = SlintCursor {
                    src: cur.src,
                    pos: after_tr,
                    line: cur.line,
                };
                probe.skip_ws_and_comments();
                if probe.peek() == Some('(') {
                    probe.bump();
                    probe.skip_ws_and_comments();
                    if let Some(first) = probe.parse_string() {
                        probe.skip_ws_and_comments();
                        let (msgctxt, msgid) = if probe.peek_str("=>") {
                            probe.bump();
                            probe.bump();
                            probe.skip_ws_and_comments();
                            if let Some(second) = probe.parse_string() {
                                (Some(first), second)
                            } else {
                                cur.pos = probe.pos;
                                cur.line = probe.line;
                                continue;
                            }
                        } else {
                            (None, first)
                        };
                        probe.skip_ws_and_comments();
                        let msgid_plural = if probe.peek() == Some('|') {
                            probe.bump();
                            probe.skip_ws_and_comments();
                            probe.parse_string()
                        } else {
                            None
                        };
                        record_entry(entries, msgctxt, msgid, msgid_plural, rel_path, call_line);
                        cur.pos = probe.pos;
                        cur.line = probe.line;
                        continue;
                    }
                }
            }
        }
        cur.bump();
    }
}

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn try_slint_tr_extractor(
    root: &Path,
    slint_rel_files: &[String],
    entries: &mut BTreeMap<EntryKey, ExtractedEntry>,
) -> Result<bool, String> {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = std::env::temp_dir().join(format!(
        "vivi_slint_extract_{}_{}.pot",
        std::process::id(),
        seq
    ));
    let _guard = TempFileGuard(tmp_path.clone());

    let output = match Command::new("slint-tr-extractor")
        .current_dir(root)
        .arg("--no-default-translation-context")
        .arg("-o")
        .arg(&tmp_path)
        .args(slint_rel_files)
        .output()
    {
        Ok(out) => out,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("failed to execute slint-tr-extractor: {e}")),
    };

    if !output.status.success() {
        return Err(format!(
            "slint-tr-extractor failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }

    let _ = std::fs::read_to_string(&tmp_path)
        .map_err(|e| format!("failed to read slint-tr-extractor output: {e}"))?;
    let po = pofile(tmp_path.as_path())
        .map_err(|e| format!("failed to parse slint-tr-extractor output: {e}"))?;

    for entry in po.entries {
        if entry.obsolete || entry.msgid.is_empty() {
            continue;
        }
        if entry.occurrences.is_empty() {
            record_entry(
                entries,
                entry.msgctxt,
                entry.msgid,
                entry.msgid_plural,
                "",
                0,
            );
        } else {
            for (path, line_str) in entry.occurrences {
                let line = line_str.parse::<usize>().unwrap_or(0);
                let normalized = rel_forward_slash(root, Path::new(&path));
                record_entry(
                    entries,
                    entry.msgctxt.clone(),
                    entry.msgid.clone(),
                    entry.msgid_plural.clone(),
                    &normalized,
                    line,
                );
            }
        }
    }

    Ok(true)
}

fn collect_files_with_ext(root: &Path, subdir: &str, ext: &str) -> Result<Vec<PathBuf>, String> {
    let base = root.join(subdir);
    if !base.exists() {
        return Ok(Vec::new());
    }
    let mut files = Vec::new();
    for entry in WalkDir::new(&base) {
        let entry = entry.map_err(|e| format!("walk error under {}: {e}", base.display()))?;
        if entry.file_type().is_file()
            && entry
                .path()
                .extension()
                .and_then(|s| s.to_str())
                .is_some_and(|e| e == ext)
        {
            files.push(entry.into_path());
        }
    }
    files.sort_by_key(|p| rel_forward_slash(root, p));
    Ok(files)
}

fn extract_from_dir(root: &Path) -> Result<BTreeMap<EntryKey, ExtractedEntry>, String> {
    let mut entries = BTreeMap::new();

    let slint_files = collect_files_with_ext(root, "ui", "slint")?;
    if !slint_files.is_empty() {
        let slint_rels: Vec<String> = slint_files
            .iter()
            .map(|p| rel_forward_slash(root, p))
            .collect();
        if !try_slint_tr_extractor(root, &slint_rels, &mut entries)? {
            for (path, rel) in slint_files.iter().zip(slint_rels.iter()) {
                let src = std::fs::read_to_string(path)
                    .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
                extract_slint_source(&src, rel, &mut entries);
            }
        }
    }

    let rust_files = collect_files_with_ext(root, "src", "rs")?;
    for path in rust_files {
        let rel = rel_forward_slash(root, &path);
        let src = std::fs::read_to_string(&path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        extract_rust_source(&src, &rel, &mut entries);
    }

    for entry in entries.values_mut() {
        entry.occurrences.sort();
        entry.occurrences.dedup();
    }

    Ok(entries)
}

// ---------------------------------------------------------------------------
// PO serialization & merge
// ---------------------------------------------------------------------------

fn po_escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{b}' => out.push_str("\\v"),
            '\u{c}' => out.push_str("\\f"),
            '\\' => out.push_str("\\\\"),
            c => out.push(c),
        }
    }
    out
}

fn format_po_field(prefix: &str, keyword: &str, value: &str) -> String {
    if !value.contains('\n') {
        return format!("{prefix}{keyword} \"{}\"\n", po_escape(value));
    }
    let mut out = format!("{prefix}{keyword} \"\"\n");
    let parts: Vec<&str> = value.split('\n').collect();
    for (idx, part) in parts.iter().enumerate() {
        let is_last = idx + 1 == parts.len();
        if is_last && part.is_empty() {
            break;
        }
        let escaped = po_escape(part);
        if is_last {
            let _ = writeln!(out, "{prefix}\"{escaped}\"");
        } else {
            let _ = writeln!(out, "{prefix}\"{escaped}\\n\"");
        }
    }
    out
}

fn format_po_record(rec: &PoRecord) -> String {
    let mut out = String::new();
    if let Some(tcomment) = &rec.tcomment {
        for line in tcomment.lines() {
            if line.is_empty() {
                out.push_str("#\n");
            } else {
                let _ = writeln!(out, "# {line}");
            }
        }
    }
    if let Some(comment) = &rec.comment {
        for line in comment.lines() {
            if line.is_empty() {
                out.push_str("#.\n");
            } else {
                let _ = writeln!(out, "#. {line}");
            }
        }
    }
    if !rec.flags.is_empty() {
        let _ = writeln!(out, "#, {}", rec.flags.join(", "));
    }

    let prev_prefix = if rec.obsolete { "#~| " } else { "#| " };
    if let Some(pm_ctx) = &rec.previous_msgctxt {
        out.push_str(&format_po_field(prev_prefix, "msgctxt", pm_ctx));
    }
    if let Some(pm_id) = &rec.previous_msgid {
        out.push_str(&format_po_field(prev_prefix, "msgid", pm_id));
    }
    if let Some(pm_plural) = &rec.previous_msgid_plural {
        out.push_str(&format_po_field(prev_prefix, "msgid_plural", pm_plural));
    }

    let prefix = if rec.obsolete { "#~ " } else { "" };
    if let Some(ctx) = rec.msgctxt.as_deref().filter(|s| !s.is_empty()) {
        out.push_str(&format_po_field(prefix, "msgctxt", ctx));
    }
    out.push_str(&format_po_field(prefix, "msgid", &rec.msgid));
    if let Some(plural) = &rec.msgid_plural {
        out.push_str(&format_po_field(prefix, "msgid_plural", plural));
        for (idx, form) in rec.msgstr_plural.iter().enumerate() {
            let kw = format!("msgstr[{idx}]");
            out.push_str(&format_po_field(prefix, &kw, form));
        }
    } else {
        out.push_str(&format_po_field(
            prefix,
            "msgstr",
            rec.msgstr.as_deref().unwrap_or(""),
        ));
    }
    out
}

fn render_pot(entries: &BTreeMap<EntryKey, ExtractedEntry>) -> String {
    let mut out = String::from(
        "# Vivi translation template.\n\
         # Generated by `cargo run --bin vivi-i18n -- extract`.\n\
         msgid \"\"\n\
         msgstr \"\"\n\
         \"Project-Id-Version: vivi\\n\"\n\
         \"MIME-Version: 1.0\\n\"\n\
         \"Content-Type: text/plain; charset=UTF-8\\n\"\n\
         \"Content-Transfer-Encoding: 8bit\\n\"\n",
    );

    for entry in entries.values() {
        out.push('\n');
        let msgstr_plural = if entry.msgid_plural.is_some() {
            vec![String::new(), String::new()]
        } else {
            Vec::new()
        };
        let rec = PoRecord {
            msgctxt: entry.msgctxt.clone(),
            msgid: entry.msgid.clone(),
            msgid_plural: entry.msgid_plural.clone(),
            msgstr: if entry.msgid_plural.is_some() {
                None
            } else {
                Some(String::new())
            },
            msgstr_plural,
            obsolete: false,
            comment: None,
            tcomment: None,
            flags: Vec::new(),
            previous_msgctxt: None,
            previous_msgid: None,
            previous_msgid_plural: None,
        };
        out.push_str(&format_po_record(&rec));
    }
    out
}

fn extract_header_block(raw: &str) -> Option<String> {
    let stripped = raw.strip_prefix('\u{feff}').unwrap_or(raw);
    let mut lines = Vec::new();
    let mut saw_header_msgid = false;
    let mut saw_header_msgstr = false;

    for line in stripped.split('\n') {
        let line = line.strip_suffix('\r').unwrap_or(line);
        let trimmed = line.trim();
        if !saw_header_msgid {
            if trimmed == "msgid \"\"" {
                saw_header_msgid = true;
                lines.push(line);
                continue;
            }
            if trimmed.is_empty() || trimmed.starts_with('#') {
                lines.push(line);
                continue;
            }
            return None;
        }
        if !saw_header_msgstr {
            if trimmed == "msgstr \"\"" {
                saw_header_msgstr = true;
                lines.push(line);
                continue;
            }
            if trimmed.starts_with('"') {
                lines.push(line);
                continue;
            }
            return None;
        }
        if trimmed.is_empty() {
            break;
        }
        lines.push(line);
    }

    if saw_header_msgid && saw_header_msgstr {
        let mut out = lines.join("\n");
        out.push('\n');
        Some(out)
    } else {
        None
    }
}

fn parse_po_str(content: &str, label: &str) -> Result<rspolib::POFile, String> {
    // Pass content via a temp file when it happens to look like an existing path; otherwise
    // `rspolib::pofile` parses `&str` content directly (never pass `Vec<u8>` due to rspolib 0.1.2 bug).
    if Path::new(content).is_file() {
        return Err(format!(
            "refusing to parse {label}: content unexpectedly matches an existing file path"
        ));
    }
    pofile(content).map_err(|e| format!("failed to parse {label}: {e}"))
}

fn parse_po_path(path: &Path) -> Result<(String, rspolib::POFile), String> {
    let content = std::fs::read_to_string(path)
        .map_err(|e| format!("invalid UTF-8 or unreadable file {}: {e}", path.display()))?;
    // rspolib 0.1.2's `From<Vec<u8>>` leaves `path_or_content` empty and silently parses nothing.
    let po = if path.to_str().is_some() {
        pofile(path)
    } else {
        pofile(content.as_str())
    }
    .map_err(|e| format!("failed to parse {}: {e}", path.display()))?;
    Ok((content, po))
}

fn has_meaningful_work(entry: &rspolib::POEntry) -> bool {
    let has_singular = entry.msgstr.as_deref().is_some_and(|s| !s.is_empty());
    let has_plural = entry.msgstr_plural.iter().any(|s| !s.is_empty());
    has_singular || has_plural || !entry.flags.is_empty() || entry.tcomment.is_some()
}

fn merge_po_content(
    existing_po: &str,
    pot_content: &str,
    po_label: &str,
) -> Result<String, String> {
    let po = parse_po_str(existing_po, po_label)?;
    let pot = parse_po_str(pot_content, "vivi.pot")?;

    let plural_header = po
        .metadata
        .get("Plural-Forms")
        .map(String::as_str)
        .ok_or_else(|| format!("{po_label}: missing Plural-Forms header"))?;
    let (nplurals, _) = i18n_po::parse_plural_expr(plural_header)
        .map_err(|e| format!("{po_label}: invalid Plural-Forms header: {e}"))?;

    let mut existing_map: BTreeMap<EntryKey, rspolib::POEntry> = BTreeMap::new();
    for entry in po.entries {
        if entry.msgid.is_empty() {
            continue;
        }
        let key = EntryKey::new(entry.msgctxt.clone(), entry.msgid.clone());
        match existing_map.get(&key) {
            Some(prev) if !prev.obsolete && entry.obsolete => {}
            _ => {
                existing_map.insert(key, entry);
            }
        }
    }

    let mut active_records = Vec::new();
    let mut seen_pot_keys = BTreeSet::new();

    for pot_entry in pot.entries {
        if pot_entry.obsolete || pot_entry.msgid.is_empty() {
            continue;
        }
        let key = EntryKey::new(pot_entry.msgctxt.clone(), pot_entry.msgid.clone());
        if !seen_pot_keys.insert(key.clone()) {
            continue;
        }
        let existing = existing_map.remove(&key);
        let is_plural = pot_entry.msgid_plural.is_some();

        let (msgstr, msgstr_plural, flags, tcomment, prev_ctx, prev_id, prev_plural) =
            if let Some(ex) = existing {
                let (ms, msp) = if is_plural {
                    let mut forms = ex.msgstr_plural;
                    if forms.len() < nplurals {
                        forms.resize(nplurals, String::new());
                    }
                    (None, forms)
                } else {
                    (Some(ex.msgstr.unwrap_or_default()), Vec::new())
                };
                (
                    ms,
                    msp,
                    ex.flags,
                    ex.tcomment,
                    ex.previous_msgctxt,
                    ex.previous_msgid,
                    ex.previous_msgid_plural,
                )
            } else if is_plural {
                (
                    None,
                    vec![String::new(); nplurals],
                    Vec::new(),
                    None,
                    None,
                    None,
                    None,
                )
            } else {
                (
                    Some(String::new()),
                    Vec::new(),
                    Vec::new(),
                    None,
                    None,
                    None,
                    None,
                )
            };

        active_records.push(PoRecord {
            msgctxt: key.msgctxt,
            msgid: key.msgid,
            msgid_plural: pot_entry.msgid_plural,
            msgstr,
            msgstr_plural,
            obsolete: false,
            comment: pot_entry.comment,
            tcomment,
            flags,
            previous_msgctxt: prev_ctx,
            previous_msgid: prev_id,
            previous_msgid_plural: prev_plural,
        });
    }

    let mut obsolete_records = Vec::new();
    for (key, ex) in existing_map {
        if !has_meaningful_work(&ex) {
            continue;
        }
        obsolete_records.push(PoRecord {
            msgctxt: key.msgctxt,
            msgid: key.msgid,
            msgid_plural: ex.msgid_plural,
            msgstr: ex.msgstr,
            msgstr_plural: ex.msgstr_plural,
            obsolete: true,
            comment: ex.comment,
            tcomment: ex.tcomment,
            flags: ex.flags,
            previous_msgctxt: ex.previous_msgctxt,
            previous_msgid: ex.previous_msgid,
            previous_msgid_plural: ex.previous_msgid_plural,
        });
    }

    let mut out = extract_header_block(existing_po).unwrap_or_else(|| {
        format!(
            "msgid \"\"\n\
             msgstr \"\"\n\
             \"Content-Type: text/plain; charset=UTF-8\\n\"\n\
             \"Plural-Forms: {plural_header}\\n\"\n"
        )
    });

    for rec in active_records.iter().chain(obsolete_records.iter()) {
        out.push('\n');
        out.push_str(&format_po_record(rec));
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Validation (`check`)
// ---------------------------------------------------------------------------

fn extract_placeholders(s: &str) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    let mut chars = s.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '{' {
            if chars.peek() == Some(&'{') {
                chars.next();
                continue;
            }
            let mut key = String::new();
            let mut closed = false;
            while let Some(inner) = chars.next() {
                if inner == '}' {
                    closed = true;
                    break;
                }
                if inner == '{' {
                    key.clear();
                    if chars.peek() == Some(&'{') {
                        chars.next();
                        break;
                    }
                    continue;
                }
                key.push(inner);
            }
            if closed
                && (key.is_empty() || key.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
            {
                *counts.entry(key).or_insert(0) += 1;
            }
        } else if ch == '}' && chars.peek() == Some(&'}') {
            chars.next();
        }
    }
    counts
}

fn format_placeholder_map(map: &BTreeMap<String, usize>) -> String {
    if map.is_empty() {
        return "(none)".to_string();
    }
    let mut items = Vec::new();
    for (k, count) in map {
        for _ in 0..*count {
            items.push(format!("{{{k}}}"));
        }
    }
    items.join(", ")
}

fn check_po_file(po_dir: &str, po: &rspolib::POFile) -> Result<(usize, usize), Vec<String>> {
    let mut errors = Vec::new();
    let plural_header = match po.metadata.get("Plural-Forms") {
        Some(h) => h.as_str(),
        None => {
            errors.push(format!("{po_dir}: missing Plural-Forms header"));
            return Err(errors);
        }
    };
    let (nplurals, _) = match i18n_po::parse_plural_expr(plural_header) {
        Ok(parsed) => parsed,
        Err(e) => {
            errors.push(format!("{po_dir}: invalid Plural-Forms header: {e}"));
            return Err(errors);
        }
    };

    let mut seen_keys = BTreeSet::new();
    let mut total = 0usize;
    let mut translated = 0usize;

    for entry in &po.entries {
        if entry.obsolete || entry.msgid.is_empty() {
            continue;
        }
        let key = EntryKey::new(entry.msgctxt.clone(), entry.msgid.clone());
        if !seen_keys.insert(key) {
            errors.push(format!(
                "{po_dir}: duplicate active entry {:?} (ctx={:?})",
                entry.msgid, entry.msgctxt
            ));
        }

        total += 1;
        let fuzzy = entry.fuzzy();
        let msgid_ph = extract_placeholders(&entry.msgid);

        if let Some(plural) = &entry.msgid_plural {
            if entry.msgstr_plural.len() != nplurals {
                errors.push(format!(
                    "{po_dir}: entry {:?} has {} plural forms, expected {nplurals}",
                    entry.msgid,
                    entry.msgstr_plural.len()
                ));
            }
            let plural_ph = extract_placeholders(plural);
            if !fuzzy {
                for (idx, form) in entry.msgstr_plural.iter().enumerate() {
                    if form.is_empty() {
                        continue;
                    }
                    let expected = if idx == 0 && nplurals > 1 {
                        &msgid_ph
                    } else {
                        &plural_ph
                    };
                    let actual = extract_placeholders(form);
                    if actual != *expected {
                        errors.push(format!(
                            "{po_dir}: placeholder mismatch in {:?} msgstr[{idx}]: expected {}, found {}",
                            entry.msgid,
                            format_placeholder_map(expected),
                            format_placeholder_map(&actual)
                        ));
                    }
                }
                if entry.msgstr_plural.len() == nplurals
                    && entry.msgstr_plural.iter().all(|s| !s.is_empty())
                {
                    translated += 1;
                }
            }
        } else if !fuzzy {
            if let Some(msgstr) = &entry.msgstr {
                if !msgstr.is_empty() {
                    let actual = extract_placeholders(msgstr);
                    if actual != msgid_ph {
                        errors.push(format!(
                            "{po_dir}: placeholder mismatch in {:?}: expected {}, found {}",
                            entry.msgid,
                            format_placeholder_map(&msgid_ph),
                            format_placeholder_map(&actual)
                        ));
                    }
                    translated += 1;
                }
            }
        }
    }

    if errors.is_empty() {
        Ok((translated, total))
    } else {
        Err(errors)
    }
}

/// Report active `.po` entries missing from the sources (stale) and source strings
/// missing from the `.po` file.
fn check_against_sources(
    po_dir: &str,
    po: &rspolib::POFile,
    entries: &BTreeMap<EntryKey, ExtractedEntry>,
) -> Vec<String> {
    let mut errors = Vec::new();
    let mut present = BTreeSet::new();
    for entry in &po.entries {
        if entry.obsolete || entry.msgid.is_empty() {
            continue;
        }
        let key = EntryKey::new(entry.msgctxt.clone(), entry.msgid.clone());
        match entries.get(&key) {
            Some(src) => {
                if src.msgid_plural.is_some() != entry.msgid_plural.is_some() {
                    errors.push(format!(
                        "{po_dir}: plural form of {:?} differs from the sources",
                        entry.msgid
                    ));
                }
            }
            None => errors.push(format!(
                "{po_dir}: stale entry {:?} (ctx={:?}) is no longer in the sources",
                entry.msgid, entry.msgctxt
            )),
        }
        present.insert(key);
    }
    for key in entries.keys() {
        if !present.contains(key) {
            errors.push(format!(
                "{po_dir}: missing entry {:?} (ctx={:?}); run `vivi-i18n update`",
                key.msgid, key.msgctxt
            ));
        }
    }
    errors
}

fn check_locales(
    locales_dir: &Path,
    requires: &[(String, f64)],
) -> Result<Vec<String>, Vec<String>> {
    let mut errors = Vec::new();
    let mut reports = Vec::new();

    // Compare catalogs against the strings currently in the sources, so no committed
    // `locales/vivi.pot` is needed. Skipped when `locales_dir` has no source tree beside it.
    let source_root = locales_dir.parent().map(|p| {
        if p.as_os_str().is_empty() {
            Path::new(".")
        } else {
            p
        }
    });
    let extracted = match source_root {
        Some(root) if root.join("src").is_dir() || root.join("ui").is_dir() => {
            match extract_from_dir(root) {
                Ok(entries) => Some(entries),
                Err(e) => {
                    errors.push(e);
                    None
                }
            }
        }
        _ => None,
    };

    let po_files = match i18n_po::discover_po_files(locales_dir) {
        Ok(list) => list,
        Err(e) => {
            errors.push(e);
            return Err(errors);
        }
    };

    let mut coverage: BTreeMap<String, f64> = BTreeMap::new();
    for (po_dir, po_path) in po_files {
        let (_, po) = match parse_po_path(&po_path) {
            Ok(parsed) => parsed,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        if let Some(entries) = &extracted {
            errors.extend(check_against_sources(&po_dir, &po, entries));
        }
        match check_po_file(&po_dir, &po) {
            Ok((translated, total)) => {
                let pct = if total == 0 {
                    100.0
                } else {
                    (translated as f64 / total as f64) * 100.0
                };
                coverage.insert(po_dir.clone(), pct);
                reports.push(format!("{po_dir}: {translated}/{total} ({pct:.1}%)"));
            }
            Err(mut file_errors) => {
                errors.append(&mut file_errors);
            }
        }
    }

    for (req_lang, min_pct) in requires {
        let normalized = req_lang.replace('-', "_");
        match coverage
            .iter()
            .find(|(po_dir, _)| po_dir.replace('-', "_").eq_ignore_ascii_case(&normalized))
        {
            Some((po_dir, pct)) => {
                if *pct + 1e-9 < *min_pct {
                    errors.push(format!(
                        "{po_dir}: coverage {pct:.1}% is below required {min_pct:.1}%"
                    ));
                }
            }
            None => {
                errors.push(format!(
                    "required locale {req_lang:?} not found under {}",
                    locales_dir.display()
                ));
            }
        }
    }

    if errors.is_empty() {
        Ok(reports)
    } else {
        Err(errors)
    }
}

// ---------------------------------------------------------------------------
// CLI entry point
// ---------------------------------------------------------------------------

fn parse_require_spec(spec: &str) -> Result<(String, f64), String> {
    let (lang, pct_str) = spec
        .split_once(':')
        .ok_or_else(|| format!("invalid --require value {spec:?}; expected <lang>:<pct>"))?;
    let lang = lang.trim();
    if lang.is_empty() {
        return Err(format!("empty language in --require value {spec:?}"));
    }
    let pct = pct_str
        .trim()
        .parse::<f64>()
        .map_err(|e| format!("invalid percentage in --require {spec:?}: {e}"))?;
    if !pct.is_finite() || !(0.0..=100.0).contains(&pct) {
        return Err(format!(
            "percentage out of range (0..=100) in --require {spec:?}"
        ));
    }
    Ok((lang.to_string(), pct))
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = args.first().map(String::as_str) else {
        return Err("usage: vivi-i18n <extract|update|check> [options]".into());
    };
    let rest = &args[1..];

    match cmd {
        "extract" => {
            if !rest.is_empty() {
                return Err(format!(
                    "unexpected arguments for extract: {}",
                    rest.join(" ")
                ));
            }
            let root = Path::new(".");
            let entries = extract_from_dir(root)?;
            let pot_path = root.join("locales").join("vivi.pot");
            if let Some(parent) = pot_path.parent() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
            }
            std::fs::write(&pot_path, render_pot(&entries))
                .map_err(|e| format!("failed to write {}: {e}", pot_path.display()))?;
            println!(
                "extracted {} entries to {}",
                entries.len(),
                pot_path.display()
            );
            Ok(())
        }
        "update" => {
            if !rest.is_empty() {
                return Err(format!(
                    "unexpected arguments for update: {}",
                    rest.join(" ")
                ));
            }
            let locales_dir = Path::new("locales");
            // Extract straight from the sources; `locales/vivi.pot` is not committed.
            let entries = extract_from_dir(Path::new("."))?;
            let pot_content = render_pot(&entries);
            let po_files = i18n_po::discover_po_files(locales_dir)?;
            for (po_dir, po_path) in po_files {
                let existing = std::fs::read_to_string(&po_path)
                    .map_err(|e| format!("failed to read {}: {e}", po_path.display()))?;
                let merged = merge_po_content(&existing, &pot_content, &po_dir)?;
                std::fs::write(&po_path, merged)
                    .map_err(|e| format!("failed to write {}: {e}", po_path.display()))?;
                println!("updated {}", po_path.display());
            }
            Ok(())
        }
        "check" => {
            let mut requires = Vec::new();
            let mut i = 0usize;
            while i < rest.len() {
                if rest[i] == "--require" {
                    let spec = rest
                        .get(i + 1)
                        .ok_or_else(|| "missing value after --require".to_string())?;
                    requires.push(parse_require_spec(spec)?);
                    i += 2;
                } else if let Some(spec) = rest[i].strip_prefix("--require=") {
                    requires.push(parse_require_spec(spec)?);
                    i += 1;
                } else {
                    return Err(format!("unknown option for check: {}", rest[i]));
                }
            }
            match check_locales(Path::new("locales"), &requires) {
                Ok(reports) => {
                    for line in reports {
                        println!("{line}");
                    }
                    Ok(())
                }
                Err(errs) => Err(errs.join("\n")),
            }
        }
        other => Err(format!(
            "unknown subcommand {other:?}; expected extract, update, or check"
        )),
    }
}

fn main() {
    if let Err(err) = run() {
        eprintln!("vivi-i18n: {err}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "vivi_i18n_cli_test_{}_{}_{}",
                label,
                std::process::id(),
                seq
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn write_po(dir: &Path, lang: &str, content: &str) {
        let po_dir = dir.join(lang).join("LC_MESSAGES");
        std::fs::create_dir_all(&po_dir).unwrap();
        std::fs::write(po_dir.join("vivi.po"), content).unwrap();
    }

    fn key(ctx: Option<&str>, msgid: &str) -> EntryKey {
        EntryKey {
            msgctxt: ctx.map(str::to_string),
            msgid: msgid.to_string(),
        }
    }

    #[test]
    fn extract_rust_and_slint_calls() {
        let slint_src = r#"
// @tr("ignored line comment")
/* @tr("ignored block comment") */
export component Demo {
    text: @tr("Close");
    t2: @tr("menu" => "Open");
    t3: @tr("{n} item" | "{n} items" % c);
    t4: @tr("ctx" => "{n} file" | "{n} files" % c);
    t5: @tr("Version {} available", About.latest);
    t6: @tr("Close"); // duplicate
    t7: "@tr(\"ignored in string\")";
    t8: @tr("Quote \"hi\"\nline");
    t9: @tr(
        "Multi-line"
    );
}
"#;
        let rust_src = r##"
// i18n::tr("ignored line comment")
/* /* nested */ tr("ignored block comment") */
fn demo(name: &str, c: u64) {
    let _ = i18n::tr("Save");
    let _ = crate::i18n::tr("Save"); // duplicate
    let _ = tr_ctx("tray", "Quit");
    let _ = tr_n("{n} song", "{n} songs", c);
    let _ = tr_n_ctx("queue", "{n} row", "{n} rows", c);
    let _ = tr_fmt("Version {ver}", &[("ver", &name)]);
    let _ = tr_fmt_ctx("about", "Build {id}", &[("id", &name)]);
    let _ = tr1("Open {}", name);
    let _ = tr_mark("Skip Intro & Credits");
    let _ = tr(r#"Raw "string""#);
    // Must not false-match unrelated identifiers or method calls.
    let _ = substr("nope");
    let _ = str("nope");
    let _ = obj.tr("nope");
    let _ = other_mod::tr("nope");
    let _ = tr_ctx("", "Empty ctx normalizes");
}

fn shadowed() {
    let tr = |k: &str| k;
    let _ = tr("sub");
    let _ = tr("audio");
    let _ = i18n::tr("Qualified still extracted");
}

#[cfg(test)]
mod tests {
    #[test]
    fn ignored() {
        let _ = tr("Test fixture must not leak");
    }
}
"##;

        let mut entries = BTreeMap::new();
        extract_slint_source(slint_src, "ui/demo.slint", &mut entries);
        extract_rust_source(rust_src, "src/demo.rs", &mut entries);

        let close = entries.get(&key(None, "Close")).expect("Close");
        assert_eq!(close.msgid_plural, None);
        assert_eq!(close.occurrences.len(), 2);

        let open = entries.get(&key(Some("menu"), "Open")).expect("menu/Open");
        assert_eq!(open.msgid_plural, None);

        let item = entries.get(&key(None, "{n} item")).expect("{n} item");
        assert_eq!(item.msgid_plural.as_deref(), Some("{n} items"));

        let file = entries
            .get(&key(Some("ctx"), "{n} file"))
            .expect("ctx/{n} file");
        assert_eq!(file.msgid_plural.as_deref(), Some("{n} files"));

        assert!(entries.contains_key(&key(None, "Version {} available")));
        assert!(entries.contains_key(&key(None, "Quote \"hi\"\nline")));
        assert!(entries.contains_key(&key(None, "Multi-line")));

        let save = entries.get(&key(None, "Save")).expect("Save");
        assert_eq!(save.occurrences.len(), 2);

        assert!(entries.contains_key(&key(Some("tray"), "Quit")));
        assert_eq!(
            entries
                .get(&key(None, "{n} song"))
                .and_then(|e| e.msgid_plural.as_deref()),
            Some("{n} songs")
        );
        assert_eq!(
            entries
                .get(&key(Some("queue"), "{n} row"))
                .and_then(|e| e.msgid_plural.as_deref()),
            Some("{n} rows")
        );
        assert!(entries.contains_key(&key(None, "Version {ver}")));
        assert!(entries.contains_key(&key(Some("about"), "Build {id}")));
        assert!(entries.contains_key(&key(None, "Open {}")));
        assert!(entries.contains_key(&key(None, "Skip Intro & Credits")));
        assert!(entries.contains_key(&key(None, "Raw \"string\"")));
        assert!(entries.contains_key(&key(None, "Empty ctx normalizes")));
        assert!(entries.contains_key(&key(None, "Qualified still extracted")));

        // Verify ignored items did NOT leak.
        for bad in [
            "ignored line comment",
            "ignored block comment",
            "@tr(\"ignored in string\")",
            "ignored in string",
            "nope",
            "sub",
            "audio",
            "Test fixture must not leak",
        ] {
            assert!(
                !entries.keys().any(|k| k.msgid == bad),
                "unexpectedly extracted {bad:?}"
            );
        }
    }

    #[test]
    fn check_catches_placeholder_mismatch() {
        let header = r#"msgid ""
msgstr ""
"Content-Type: text/plain; charset=UTF-8\n"
"Plural-Forms: nplurals=1; plural=0;\n"
"#;

        // Wrong named placeholder.
        let d1 = TempDir::new("ph_rename");
        write_po(
            d1.path(),
            "zh_CN",
            &format!(
                "{header}\nmsgid \"Version {{ver}} available\"\nmsgstr \"有新版本 {{version}}\"\n"
            ),
        );
        assert!(
            check_locales(d1.path(), &[]).is_err(),
            "expected mismatch error for {{ver}} vs {{version}}"
        );

        // Dropped {n} in plural entry.
        let d2 = TempDir::new("ph_drop_plural");
        write_po(
            d2.path(),
            "zh_CN",
            &format!(
                "{header}\nmsgid \"{{n}} item\"\nmsgid_plural \"{{n}} items\"\nmsgstr[0] \"个项目\"\n"
            ),
        );
        assert!(
            check_locales(d2.path(), &[]).is_err(),
            "expected mismatch error when {{n}} is dropped"
        );

        // Reordered placeholders and escaped braces must pass.
        let d3 = TempDir::new("ph_reordered");
        write_po(
            d3.path(),
            "zh_CN",
            &format!(
                "{header}\nmsgid \"{{a}} {{b}} {{{{lit}}}}\"\nmsgstr \"{{b}} {{a}} {{{{other}}}}\"\n"
            ),
        );
        assert!(
            check_locales(d3.path(), &[]).is_ok(),
            "reordered placeholders with escaped braces should pass"
        );

        // Wrong positional count must fail.
        let d4 = TempDir::new("ph_dup");
        write_po(
            d4.path(),
            "zh_CN",
            &format!("{header}\nmsgid \"{{}} and {{}}\"\nmsgstr \"只有 {{}}\"\n"),
        );
        assert!(
            check_locales(d4.path(), &[]).is_err(),
            "expected mismatch error for placeholder count"
        );

        // Fuzzy entry with mismatched placeholders is ignored until reviewed.
        let d5 = TempDir::new("ph_fuzzy");
        write_po(
            d5.path(),
            "zh_CN",
            &format!("{header}\n#, fuzzy\nmsgid \"Hello {{name}}\"\nmsgstr \"你好\"\n"),
        );
        assert!(check_locales(d5.path(), &[]).is_ok());

        // Invalid UTF-8 and wrong plural form count must fail.
        let d6 = TempDir::new("bad_utf8");
        let po_dir = d6.path().join("zh_CN").join("LC_MESSAGES");
        std::fs::create_dir_all(&po_dir).unwrap();
        std::fs::write(po_dir.join("vivi.po"), [0xffu8, 0xfe, 0x00]).unwrap();
        assert!(check_locales(d6.path(), &[]).is_err());

        let d7 = TempDir::new("bad_nplurals");
        write_po(
            d7.path(),
            "zh_CN",
            &format!(
                "{header}\nmsgid \"{{n}} item\"\nmsgid_plural \"{{n}} items\"\nmsgstr[0] \"{{n}} 项\"\nmsgstr[1] \"{{n}} 项\"\n"
            ),
        );
        assert!(check_locales(d7.path(), &[]).is_err());
    }

    #[test]
    fn check_enforces_coverage_threshold() {
        let header = r#"msgid ""
msgstr ""
"Content-Type: text/plain; charset=UTF-8\n"
"Plural-Forms: nplurals=1; plural=0;\n"
"#;

        let half = TempDir::new("cov_half");
        write_po(
            half.path(),
            "zh_CN",
            &format!("{header}\nmsgid \"One\"\nmsgstr \"一\"\n\nmsgid \"Two\"\nmsgstr \"\"\n"),
        );
        assert!(
            check_locales(half.path(), &[]).is_ok(),
            "bare check should pass at 50%"
        );
        assert!(
            check_locales(half.path(), &[("zh_CN".into(), 100.0)]).is_err(),
            "--require zh_CN:100 should fail at 50%"
        );
        assert!(
            check_locales(half.path(), &[("zh-CN".into(), 100.0)]).is_err(),
            "--require zh-CN:100 should match zh_CN"
        );
        assert!(
            check_locales(half.path(), &[("fr_FR".into(), 50.0)]).is_err(),
            "missing required locale should fail"
        );

        let full = TempDir::new("cov_full");
        write_po(
            full.path(),
            "zh_CN",
            &format!("{header}\nmsgid \"One\"\nmsgstr \"一\"\n\nmsgid \"Two\"\nmsgstr \"二\"\n"),
        );
        assert!(
            check_locales(full.path(), &[("zh_CN".into(), 100.0)]).is_ok(),
            "--require zh_CN:100 should pass at 100%"
        );
    }

    #[test]
    fn update_preserves_translations_headers_and_marks_obsolete() {
        let existing = r#"# Chinese translation
msgid ""
msgstr ""
"Project-Id-Version: vivi\n"
"Language: zh_CN\n"
"Content-Type: text/plain; charset=UTF-8\n"
"Plural-Forms: nplurals=1; plural=0;\n"
"X-Vivi-Autonym: 简体中文\n"

msgid "Keep"
msgstr "保留"

msgid "Removed"
msgstr "已移除"

#~ msgid "Revived"
#~ msgstr "已恢复"
"#;
        let pot = r#"msgid ""
msgstr ""
"Project-Id-Version: vivi\n"
"Content-Type: text/plain; charset=UTF-8\n"

#: ui/a.slint:1
msgid "Keep"
msgstr ""

#: src/b.rs:5
msgid "Added"
msgstr ""

#: src/b.rs:9
msgid "{n} file"
msgid_plural "{n} files"
msgstr[0] ""
msgstr[1] ""

#: src/c.rs:2
msgid "Revived"
msgstr ""
"#;
        let merged = merge_po_content(existing, pot, "zh_CN").unwrap();
        assert!(merged.contains("# Chinese translation"));
        assert!(merged.contains("\"X-Vivi-Autonym: 简体中文\\n\""));
        assert!(merged.contains("msgid \"Keep\"\nmsgstr \"保留\""));
        assert!(merged.contains("msgid \"Added\"\nmsgstr \"\""));
        assert!(merged.contains("msgid \"Revived\"\nmsgstr \"已恢复\""));
        assert!(merged.contains("msgid \"{n} file\"\nmsgid_plural \"{n} files\"\nmsgstr[0] \"\""));
        assert!(!merged.contains("msgstr[1]"), "zh_CN has nplurals=1");
        assert!(merged.contains("#~ msgid \"Removed\"\n#~ msgstr \"已移除\""));

        // Verify check passes on the merged output.
        let d = TempDir::new("merged_check");
        write_po(d.path(), "zh_CN", &merged);
        assert!(check_locales(d.path(), &[]).is_ok());
    }

    #[test]
    fn po_escape_uses_hex_vt_and_ff() {
        assert_eq!(
            po_escape("\u{8}\u{b}\u{c}\t\r\n\"\\"),
            "\\b\\v\\f\\t\\r\\n\\\"\\\\"
        );
        // Decimal 11/12 (0x0b/0x0c) escape, while DC1/DC2 (0x11/0x12) stay literal.
        assert_eq!(po_escape("\u{11}\u{12}"), "\u{11}\u{12}");
    }
}
