fn main() {
    let value = &42;
    match *value {
        42 => 21 + 21,
        _ => 0
    }
}
