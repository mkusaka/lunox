//! Dedicated local worker for trusted Lua 5.5 C API clients.
fn main() -> Result<(), String> {
    lunox::Lua::serve_c_host()
}
