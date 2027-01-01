local absent = 'missing-workspace-file.lua'
local nested = 'missing-workspace-directory/file.lua'
print(io.open(absent, 'r'))
print(pcall(dofile, absent))
print(io.open(nested, 'w'))
print(pcall(dofile, nested))
print(io.open('', 'w'))
print(pcall(dofile, ''))
