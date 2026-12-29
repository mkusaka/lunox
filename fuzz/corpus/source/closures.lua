local function capture(n)
    return function(...) return n, ... end
end
return capture(42)("a", "b")
