local function rejects(prefix, expected_calls, expected)
    local calls = 0
    local ok, chunk, message = pcall(load, function()
        calls = calls + 1
        if calls == 1 then return prefix end
        error("refill", 0)
    end, "=raw", "t")
    assert(ok and chunk == nil and message == expected, message)
    assert(calls == expected_calls)
end

rejects("return @ ", 1, "raw:1: unexpected symbol near '@'")
rejects("return @", 2, "refill")
rejects("local = @ ", 1, "raw:1: <name> expected near '='")

local function reads(parts, expected)
    local calls = 0
    local chunk = assert(load(function()
        calls = calls + 1
        return parts[calls]
    end, "=raw", "t"))
    assert(chunk() == expected)
    assert(calls == #parts + 1)
end

reads({"-- @!? `\nreturn '@!? `'"}, "@!? `")
reads({"--[=[@!?", " `]=]\nreturn \"@!", "? `", "\""}, "@!? `")
reads({"return '@!\\", "'? `'"}, "@!'? `")
