//! Minimal `smallvec` shim so unmodified upstream `src/aot/lower/operator.rs` and
//! `src/aot/ir/finish.rs` compile verbatim with standalone `rustc`.

use core::ops::{Deref, DerefMut};

pub trait Array {
    type Item;
}

impl<T, const N: usize> Array for [T; N] {
    type Item = T;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmallVecBox<A: Array>(Vec<A::Item>);

impl<A: Array> Default for SmallVecBox<A> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<A: Array> SmallVecBox<A> {
    pub fn new() -> Self {
        Self(Vec::new())
    }

    pub fn push(&mut self, value: A::Item) {
        self.0.push(value);
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(&self) -> core::slice::Iter<'_, A::Item> {
        self.0.iter()
    }

    pub fn as_slice(&self) -> &[A::Item] {
        &self.0
    }
}

impl<A: Array> Deref for SmallVecBox<A> {
    type Target = [A::Item];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<A: Array> DerefMut for SmallVecBox<A> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<A: Array> IntoIterator for SmallVecBox<A> {
    type Item = A::Item;
    type IntoIter = std::vec::IntoIter<A::Item>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, A: Array> IntoIterator for &'a SmallVecBox<A> {
    type Item = &'a A::Item;
    type IntoIter = core::slice::Iter<'a, A::Item>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<A: Array> From<Vec<A::Item>> for SmallVecBox<A> {
    fn from(v: Vec<A::Item>) -> Self {
        Self(v)
    }
}

pub use SmallVecBox as SmallVec;

#[macro_export]
macro_rules! smallvec {
    () => { $crate::SmallVec::new() };
    ($($x:expr),+ $(,)?) => { $crate::SmallVec::from(vec![$($x),+]) };
}
