pub struct HashTable<T> {
    items: Vec<(u64, T)>,
}

impl<T> Default for HashTable<T> {
    fn default() -> Self {
        HashTable { items: Vec::new() }
    }
}

impl<T> HashTable<T> {
    pub fn find(&self, hash: u64, mut eq: impl FnMut(&T) -> bool) -> Option<&T> {
        self.items
            .iter()
            .find(|(h, v)| *h == hash && eq(v))
            .map(|(_, v)| v)
    }

    pub fn insert_unique(&mut self, hash: u64, value: T, _hasher: impl Fn(&T) -> u64) {
        self.items.push((hash, value));
    }
}
