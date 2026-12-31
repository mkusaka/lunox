-- A grammar error wins over a lexical error in a later token.
for _, source in ipairs{
    "return 1 1 'abc", "x = = '\\q'", "local 1 [==[", "f( ) ) 0x",
    "return 'abc", "x = 1 'abc", "goto 1 --[[", "lo1\0l 'x", "lo1 $ 'abc",
    "local x <foo> = 1 'abc", "break 'abc", "return {1 2 'abc}", "x\n\n= = \n'a",
} do
    print(string.format('%q', source), load(source, '=lex'))
end
