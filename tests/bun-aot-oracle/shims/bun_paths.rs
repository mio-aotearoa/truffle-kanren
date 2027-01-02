pub mod fs {
    pub struct PathName<'a> {
        pub filename: &'a [u8],
        pub ext: &'a [u8],
    }

    impl<'a> PathName<'a> {
        pub fn init(path: &'a [u8]) -> PathName<'a> {
            let filename = match path.iter().rposition(|&b| b == b'/') {
                Some(pos) => &path[pos + 1..],
                None => path,
            };
            let ext = match filename.iter().rposition(|&b| b == b'.') {
                Some(pos) if pos > 0 => &filename[pos..],
                _ => b"",
            };
            PathName { filename, ext }
        }
    }
}
