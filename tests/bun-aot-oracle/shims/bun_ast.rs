#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Loader {
    Js,
    Jsx,
    Ts,
    Tsx,
    Css,
    File,
    Json,
    Jsonc,
    Json5,
    Toml,
    Yaml,
    Xml,
    Text,
    Wasm,
    Napi,
    Html,
}

impl Loader {
    pub fn from_string(ext: &[u8]) -> Option<Loader> {
        match ext {
            b".js" | b".cjs" | b".mjs" => Some(Loader::Js),
            b".jsx" => Some(Loader::Jsx),
            b".ts" | b".cts" | b".mts" => Some(Loader::Ts),
            b".tsx" => Some(Loader::Tsx),
            b".json" => Some(Loader::Json),
            b".jsonc" => Some(Loader::Jsonc),
            b".json5" => Some(Loader::Json5),
            b".toml" => Some(Loader::Toml),
            b".yaml" | b".yml" => Some(Loader::Yaml),
            b".xml" => Some(Loader::Xml),
            b".txt" | b".text" => Some(Loader::Text),
            b".css" => Some(Loader::Css),
            b".html" => Some(Loader::Html),
            b".wasm" => Some(Loader::Wasm),
            b".node" => Some(Loader::Napi),
            _ => None,
        }
    }

    pub fn from_name(name: &str) -> Option<Loader> {
        match name {
            "Js" => Some(Loader::Js),
            "Jsx" => Some(Loader::Jsx),
            "Ts" => Some(Loader::Ts),
            "Tsx" => Some(Loader::Tsx),
            "Css" => Some(Loader::Css),
            "File" => Some(Loader::File),
            "Json" => Some(Loader::Json),
            "Jsonc" => Some(Loader::Jsonc),
            "Json5" => Some(Loader::Json5),
            "Toml" => Some(Loader::Toml),
            "Yaml" => Some(Loader::Yaml),
            "Xml" => Some(Loader::Xml),
            "Text" => Some(Loader::Text),
            "Wasm" => Some(Loader::Wasm),
            "Napi" => Some(Loader::Napi),
            "Html" => Some(Loader::Html),
            _ => None,
        }
    }
}

impl From<Loader> for &'static str {
    fn from(loader: Loader) -> &'static str {
        match loader {
            Loader::Json => "json",
            Loader::Ts => "ts",
            _ => "other",
        }
    }
}
