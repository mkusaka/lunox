-- The host opens a directory, but reading it as a chunk fails.
-- An overlong component instead fails at open, with an errno explanation.
for _, name in ipairs{ ".", string.rep("x", 300) } do
    local chunk, reason = loadfile(name)
    local ok, message = pcall(dofile, name)
    assert(chunk == nil and not ok and reason == message)
    local first, last = assert(message:find(name, 1, true))
    print(message:sub(1, first - 1) .. "<file>" .. message:sub(last + 1))
end
