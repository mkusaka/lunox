local it = string.gmatch('ab', '(.)', 4)
print(select('#', it()), select('#', it()))
assert(load([[
  local ok, err = pcall(string.find, 'a', '%f[ab')
  print(ok, err)
]], '=pattern-runtime'))()
