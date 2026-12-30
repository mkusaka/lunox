local function invalid(source, expected)
    local f, err = load(source, "=parser")
    assert(not f and err == "parser:" .. expected, err)
end
for _, case in ipairs{
    {"do", "do", "end"},
    {"while true do", "while", "end"},
    {"for i=1,2 do", "for", "end"},
    {"for k,v in pairs(t) do", "for", "end"},
    {"if true then", "if", "end"},
    {"repeat", "repeat", "until"},
    {"function t:f()", "function", "end"},
    {"local function f()", "function", "end"},
    {"return function()", "function", "end"},
    {"return (1", "(", ")"},
    {"f(1", "(", ")"},
    {"return {1", "{", "}"},
} do
    local source, opening, closing = table.unpack(case)
    local short = "'" .. closing .. "' expected"
    invalid(source, "1: " .. short .. " near <eof>")
    invalid("\r\n" .. source .. "\n", "3: " .. short .. " (to close '" .. opening .. "' at line 2) near <eof>")
end
for _, case in ipairs{
    {"return 1\na=1", "2: <eof> expected near 'a'"},
    {"end", "1: <eof> expected near 'end'"},
    {"break\n", "1: break outside loop near 'break'"},
    {"local [[\nx]]", "2: <name> expected near '[[x]]'"},
    {"local 'a\\\nb'", "2: <name> expected near ''a\nb''"},
    {"local 'a\\z \n b'", "2: <name> expected near ''ab''"},
    {"local 'a\\x5cb'", "1: <name> expected near ''a\\b''"},
    {"local 'a\\0b'", "1: <name> expected near ''a'"},
    {"local [=[a\0b]=]", "1: <name> expected near '[=[a'"},
    {"return 1 [[x\ny]]", "2: <eof> expected near '[[x\ny]]'"},
    {"if true then return 1 [=[x\r\ny]=]", "2: 'end' expected (to close 'if' at line 1) near '[=[x\ny]=]'"},
    {"local 4", "1: <name> expected near '4'"},
    {"if true", "1: 'then' expected near <eof>"},
    {"for i", "1: '=' or 'in' expected near <eof>"},
    {"function f(a,)", "1: <name> or '...' expected near ')'"},
    {"function f(a\n", "2: ')' expected near <eof>"},
    {"x[1\n", "2: ']' expected near <eof>"},
    {"t:f+1", "1: function arguments expected near '+'"},
    {"(x)=1", "1: syntax error near '='"},
    {"f()=1", "1: syntax error near '='"},
    {"x, f()=1", "1: syntax error near '='"},
} do invalid(case[1], case[2]) end
for _, case in ipairs{
    {"local\nfunction\nf\n()", 4},
    {"global\nfunction\nf\n()", 4},
    {"return function\n()", 2},
    {"function\nf\n()", 1},
} do
    local source, first = case[1], case[2]
    local _, count = source:gsub("\n", "")
    invalid(source .. "\n", (count + 2) .. ": 'end' expected (to close 'function' at line " .. first .. ") near <eof>")
end
