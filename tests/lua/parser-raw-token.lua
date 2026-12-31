local function rejects(source, diagnostic, line)
    local chunk, message = load(source, "=raw", "t")
    assert(chunk == nil and message == "raw:" .. (line or 1) .. ": " .. diagnostic, message)
end

for _, token in ipairs{"@", "!", "?", "`", "$", "\\"} do
    rejects("return " .. token, "unexpected symbol near '" .. token .. "'")
    rejects("goto " .. token, "<name> expected near '" .. token .. "'")
end

rejects("local = @", "<name> expected near '='")
rejects("return ) !", "unexpected symbol near ')'")
rejects("local x <bad> @", "unknown attribute 'bad'")
rejects("return 42; ?", "<eof> expected near '?'")
rejects("break `", "break outside loop near 'break'")

for byte = 0, 255 do
    if byte < 32 or byte >= 127 then
        local token = string.char(byte)
        rejects("local = " .. token, "<name> expected near '='")
        if byte >= 9 and byte <= 13 then
            assert(select("#", assert(load("return " .. token, "=raw", "t"))()) == 0)
            assert(assert(load("return 42; " .. token, "=raw", "t"))() == 42)
            local newline = byte == 10 or byte == 13
            rejects("goto " .. token, "<name> expected near <eof>", newline and 2 or 1)
            local closing = newline and "')' expected (to close '(' at line 1)" or "')' expected"
            rejects("return (42 " .. token, closing .. " near <eof>", newline and 2 or 1)
        else
            local near = byte == 0 and "" or " near '<\\" .. byte .. ">'"
            rejects("return " .. token, "unexpected symbol" .. near)
            rejects("goto " .. token, "<name> expected" .. near)
            rejects("return 42; " .. token, "<eof> expected" .. near)
            rejects("return (42 " .. token, "')' expected" .. near)
        end
    end
end
