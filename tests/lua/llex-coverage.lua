--[=[
A long comment with a nonmatching ]==] delimiter.
]=]
--[= an incomplete opener is only a short comment
print(string.byte("\a\b", 1, 2))
for _, source in ipairs {[[return "\x]], [[return "\]]} do
    local _, message = load(source, "=lexer")
    print(message)
end
