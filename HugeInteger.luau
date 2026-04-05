--- Author: COMT

--[[

    HugeNumber - A module for supporting representation of numbers whose values go beyond even 2^53 with precision.
    Mod: HugeInteger

]]

--!native
--!optimize 2
--!strict


-- -- State

local Module = {}
Module.__index = Module

export type HugeInteger = typeof(setmetatable({} :: {
	Size: number,
	[number]: number
}, Module))


-- -- Helpers

local bit32_band = bit32.band
local bit32_bor = bit32.bor
local bit32_countlz = bit32.countlz
local bit32_lshift = bit32.lshift
local bit32_rshift = bit32.rshift

local math_ceil = math.ceil
local math_log10 = math.log10
local math_max = math.max
local math_min = math.min

local table_clone = table.clone
local table_concat = table.concat
local table_create = table.create
local table_move = table.move

local Base10DigitCorrection = math.log10(2)

local Q = table_create(0x100, 0) -- This will need to be bigger if you intend to generate strings of HugeIntegers larger than 250 digits.
local Cache = table_create(0x100, 0) -- same ngl
local Top = #Q


-- -- Functions

function Module.new(...: number): HugeInteger
	local t = {...}
	local length = #t
	t.Size = length
	return setmetatable(t, Module)
end


-- -- Metamethods

function Module.__tostring(self: HugeInteger): string
	local size = self.Size

	local bits = size * 32 - bit32_countlz(self[size])

    table_move(self, 1, size, 1, Cache)

	for _ = 0, bits * Base10DigitCorrection do
		local carry = 0
		for i = size, 1, -1 do
			local n = Cache[i] + carry * 0x100000000
			Cache[i] = n // 10
			carry = n % 10
		end
		Q[Top] = carry
		Top -= 1
	end

	local start = Top + 1
	while start < #Q and Q[start] == 0 do
		start += 1
	end

	local str = table_concat(Q, nil, start)

	Top = #Q

	return str
end


-- -- Methods

function Module.clone(self: HugeInteger): HugeInteger
	return setmetatable(table_clone(self), Module)
end

function Module.uadd(self: HugeInteger, addend: HugeInteger): HugeInteger
	local lesser_Size = self.Size
	local greater_Size = addend.Size

	local lesser, greater
	if lesser_Size <= greater_Size then
		lesser, greater = self, addend
	else
		lesser, greater = addend, self
		lesser_Size, greater_Size = greater_Size, lesser_Size
	end

	local HugeInteger = setmetatable(table_create(greater_Size + 1, 0), Module) :: HugeInteger

	local carry = 0

	for index = 1, lesser_Size do
		local n = lesser[index] + greater[index] + carry
		carry = (n >= 0x100000000) and 1 or 0
		HugeInteger[index] = n - carry * 0x100000000
	end

	for index = lesser_Size + 1, greater_Size do
		if carry == 0 then
			table_move(greater, index, greater_Size, index, HugeInteger)
			HugeInteger.Size = greater_Size
			return HugeInteger
		end

		local n = greater[index] + carry
		carry = (n >= 0x100000000) and 1 or 0
		HugeInteger[index] = n - carry * 0x100000000
	end

	if carry ~= 0 then
		local HugeInteger_Size = greater_Size + 1
		HugeInteger[HugeInteger_Size] = 1
		
		HugeInteger.Size = HugeInteger_Size
		return HugeInteger
	end

	HugeInteger.Size = greater_Size
	return HugeInteger
end

function Module.udiv_small(self: HugeInteger, dividend: number): (HugeInteger, number)
	local HugeInteger_Size = self.Size
	local HugeInteger = setmetatable(table_create(HugeInteger_Size, 0), Module) :: HugeInteger

	local remainder = 0
	for index = HugeInteger_Size, 1, -1 do
		local n = self[index] + remainder * 0x100000000
		HugeInteger[index] = n // dividend
		remainder = n % dividend
	end

	while HugeInteger_Size > 1 and HugeInteger[HugeInteger_Size] == 0 do
		HugeInteger_Size -= 1
	end

	HugeInteger.Size = HugeInteger_Size
	return setmetatable(HugeInteger, Module), remainder
end

local function lshift_limbs(self: HugeInteger, shift: number)
	local carry = 0
	local size = self.Size
	for index = 1, size do
		local n = bit32_bor(bit32_lshift(self[index], shift), carry)
		self[index] = n % 0x100000000
		carry = n // 0x100000000
	end
	if carry ~= 0 then
		size += 1
		self[size] = carry
		self.Size = size
	end
end

local function rshift_limbs(self: HugeInteger, shift: number)
	local carry = 0
	local size = self.Size
	for index = size, 1, -1 do
		local n = bit32_bor(self[index], bit32_lshift(carry, 32))
		self[index] = bit32_rshift(n, shift)
		carry = bit32_band(n, (bit32_lshift(1, shift) - 1))
	end
	while size > 1 and self[size] == 0 do
		size -= 1
	end
	self.Size = size
end

function Module.udiv(self: HugeInteger, other: HugeInteger): (HugeInteger, HugeInteger)
	local n = self.Size
	local m = other.Size

	if m == 1 then
		local HugeInteger, remainder = self:udiv_small(other[1])
		return HugeInteger, Module.new(remainder)
	end

	local shift = bit32_countlz(other[m])
	local U = self:clone()
	local V = other:clone()

	if shift ~= 0 then
		lshift_limbs(U, shift)
		lshift_limbs(V, shift)
	end

	local u_Size = U.Size
	if U[u_Size] >= 0x100000000 then
		u_Size += 1
		U[u_Size] = 0
		U.Size = u_Size
	end

	local HugeInteger_Size = n - m + 1
	local HugeInteger = setmetatable(table_create(HugeInteger_Size, 0), Module) :: HugeInteger
	local qh, ql

	for index = HugeInteger_Size, 1, -1 do
		local im = index + m
		index -= 1
		
		local uj = U[im]
		local uj1 = U[im - 1]
		local uj2 = U[im - 2]

		local v1 = V[m]
		local v2 = V[m - 1]

		local numerator = uj * 0x100000000 + uj1
		local qhat = numerator // v1
		local rhat = numerator % v1

		while qhat == 0x100000000 or (qhat * v2) > (rhat * 0x100000000 + uj2) do
			qhat -= 1
			rhat += v1
			if rhat >= 0x100000000 then
				break
			end
		end

		local borrow = 0
		for jndex = 1, m do
			local p = qhat * V[jndex]
			local t = U[index + jndex] - (p % 0x100000000) - borrow
			borrow = p // 0x100000000
			if t < 0 then
				t += 0x100000000
				borrow += 1
			end
			U[index + jndex] = t
		end

		local t = U[im] - borrow
		if t < 0 then
			qhat -= 1
			local carry = 0
			
			for jndex = 1, m do
				local t2 = U[index + jndex] + V[jndex] + carry
				carry = (t2 >= 0x100000000) and 1 or 0
				if carry == 1 then
					t2 -= 0x100000000
				end
				
				U[index + jndex] = t2
			end
			U[im] += carry
		else
			U[im] = t
		end

		index += 1
		HugeInteger[index] = qhat
	end

	if shift ~= 0 then
		rshift_limbs(U, shift)
	end

	local qlen = HugeInteger_Size
	while qlen > 1 and HugeInteger[qlen] == 0 do
		qlen -= 1
	end

	return HugeInteger, U
end

function Module.umul(self: HugeInteger, multiplier: HugeInteger): HugeInteger
	local self_Size = self.Size
	local other_Size = multiplier.Size

	local HugeInteger_Size = self_Size + other_Size
	local HugeInteger = setmetatable(table_create(HugeInteger_Size, 0), Module) :: HugeInteger

	for index_Self = 1, self_Size do
		local carry = 0
		local value_Self = self[index_Self]

        index_Self -= 1
		for index_Other = 1, other_Size do
            local index = index_Self + index_Other
			local n = HugeInteger[index] + value_Self * multiplier[index_Other] + carry
			carry = n // 0x100000000
			HugeInteger[index] = n % 0x100000000
		end

		HugeInteger[index_Self + other_Size + 1] = carry
	end

	while HugeInteger_Size > 1 and HugeInteger[HugeInteger_Size] == 0 do
		HugeInteger_Size -= 1
	end

	HugeInteger.Size = HugeInteger_Size
	return setmetatable(HugeInteger, Module)
end

function Module.usub(self: HugeInteger, subtrahend: HugeInteger): HugeInteger
	local self_Size = self.Size
	local other_Size = subtrahend.Size

	local HugeInteger = setmetatable(table_create(self_Size, 0), Module) :: HugeInteger

	local borrow = 0

	for index = 1, other_Size do
		local n = self[index] - subtrahend[index] - borrow
		if n < 0 then
			n += 0x100000000
			borrow = 1
		else
			borrow = 0
		end
		
		HugeInteger[index] = n
	end

	for index = other_Size + 1, self_Size do
		if borrow == 0 then
			table_move(self, index, self_Size, index, HugeInteger)
			break
		end

		local n = self[index] - borrow
		if n < 0 then
			n += 0x100000000
			borrow = 1
		else
			borrow = 0
		end
		
		HugeInteger[index] = n
	end

	local HugeInteger_Size = self_Size
	while HugeInteger_Size > 1 and HugeInteger[HugeInteger_Size] == 0 do
		HugeInteger_Size -= 1
	end

	HugeInteger.Size = HugeInteger_Size
	return setmetatable(HugeInteger, Module)
end


-- -- End

return Module
