-- A bad close value is blamed at the registration instruction, even stripped.
for _, case in ipairs{
    {"non-closable local", "local resource <close> = 7"},
    {"non-closable iterator", "for _ in function() end, nil, nil, 7 do end"},
} do
    local fn = assert(load(case[2], "=" .. case[1]))
    print(pcall(fn))
    print(pcall(assert(load(string.dump(fn, true)))))
end
