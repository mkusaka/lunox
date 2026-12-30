// Included by both languages. Rust rejects repeated discriminants.
// These numbers identify messages, not Lua status codes.
enum HostReply {
    StreamWrite = 201,
    StreamBuffer = 202,
    ReadBegin = 203,
    ReadPublish = 204,
    ReadGrow = 205,
    FixedLiteral = 206,
    TemporaryWrite = 207,
    FileIsOpen = 208,
    FileClose = 209,
    TemporaryControl = 210,
}
