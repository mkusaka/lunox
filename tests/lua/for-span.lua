local body = ('x=x+1;'):rep(65536)
for _, header in ipairs{'for i=1,1 do', 'for i in next, {} do'} do
  local chunk, err = load('local x=0\n' .. header .. '\n' .. body .. '\nend', '=for-span')
  print(chunk, err)
end
