local function invalid(source, expected)
    local f, err = load(source, "=expression")
    assert(not f and err == "expression:" .. expected, err)
end
for _, sep in ipairs{"", "\n", "\r", "\n\r", "\r\n", "\n\n", "\r\r", "\r\n\n"} do
    local line = (sep == "" and 1) or (#sep == 1 or sep == "\r\n" or sep == "\n\r") and 2 or 3
    for _, size in ipairs{0, 1, 119, 120, 127, 128, 129} do
        local prefix = string.rep(";", size)
        for _, suffix in ipairs{"return (", "local a=", "local a= --"} do
            invalid(prefix .. suffix .. sep, line .. ": unexpected symbol near <eof>")
        end
    end
end
invalid("function f() return ... end", "1: cannot use '...' outside a vararg function near '...'")
invalid("function f()\n return ... + 1 end", "2: cannot use '...' outside a vararg function near '...'")
invalid("if then end", "1: unexpected symbol near 'then'")
invalid("local x = end", "1: unexpected symbol near 'end'")
invalid("return (+)", "1: unexpected symbol near '+'")
