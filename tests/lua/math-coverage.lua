-- Scalar paths not exercised by the generated arithmetic corpus.
print(math.abs(4), math.abs(-4), math.abs(math.mininteger), math.ceil(2), math.floor(math.huge))
print(math.cos(0), math.tan(0), math.asin(0), math.acos(1), math.atan(0), math.atan(0, -1) == math.pi)
print(math.sqrt(4), math.exp(0), math.deg(math.pi), math.rad(180) == math.pi)
print(math.log(1), math.log(16, 2), math.log(100, 10), math.log(3, 3))
print(math.ult(-1, 0), math.ult(0, -1))
print(math.frexp(8))
print(math.frexp(0x1p-1074))
local whole, fractional = math.modf(-1.25)
print(whole, fractional, math.modf(-math.huge))
print(math.fmod(-5, 2), math.fmod(math.mininteger, -1), math.fmod(5, 2.0))
print(pcall(math.fmod, 5, 0))
print(pcall(math.max))
print(pcall(math.min))
print(math.type(false), pcall(math.type))

-- The default seed is unspecified, but it always returns two integers.
local seed1, seed2 = math.randomseed()
print(math.type(seed1), math.type(seed2))
print(math.randomseed(1, 2))
print(string.format("%a", math.random()), math.random(7), math.random(0))
for _ = 1, 12 do print(math.random(0, 1 << 62)) end
print(pcall(math.random, 2, 1))
print(pcall(math.random, 1, 2, 3))
