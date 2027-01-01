local call = assert(load([[
  print(pcall(function() local q = ''; return (false or q)() end))
  print(pcall(function() local q = ''; return (true and q)() end))
  print(pcall(function(arg) local q = ''; return (arg or q)() end, false))
]], '=folded-call'))
call()
