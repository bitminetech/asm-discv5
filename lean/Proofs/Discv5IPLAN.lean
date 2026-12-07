import Reference.Discv5IPLAN

namespace Discv5.IPLAN

set_option linter.unusedSimpArgs false

private theorem private172 (octet : BitVec 8) :
    (octet &&& 0xf0#8 == 0x10#8) = decide (16 ≤ octet.toNat ∧ octet.toNat < 32) := by
  exact (by decide +kernel : ∀ v : BitVec 8,
    (v &&& 0xf0#8 == 0x10#8) = decide (16 ≤ v.toNat ∧ v.toNat < 32)) octet

private theorem uniqueLocal (octet : BitVec 8) :
    (octet &&& 0xfe#8 == 0xfc#8) = (octet == 252#8 || octet == 253#8) := by
  exact (by decide +kernel : ∀ v : BitVec 8,
    (v &&& 0xfe#8 == 0xfc#8) = (v == 252#8 || v == 253#8)) octet

private theorem linkLocal (octet : BitVec 8) :
    (octet &&& 0xc0#8 == 0x80#8) = decide (128 ≤ octet.toNat ∧ octet.toNat < 192) := by
  exact (by decide +kernel : ∀ v : BitVec 8,
    (v &&& 0xc0#8 == 0x80#8) = decide (128 ≤ v.toNat ∧ v.toNat < 192)) octet

/-- Shared decision tree for the IPv4 branch of the three machine bodies. -/
def ipv4Branches (first second : BitVec 8) : Bool :=
  if first = 127#8 then true
  else if first = 10#8 then true
  else if first = 172#8 then second &&& 0xf0#8 == 0x10#8
  else if first = 192#8 then second == 168#8
  else if first = 169#8 then second == 254#8
  else false

theorem ipv4Branches_eq (first second : BitVec 8) :
    ipv4Branches first second = ipv4LAN first second := by
  rw [ipv4Branches, ipv4LAN, private172]
  split <;> rename_i h127
  · simp [h127]
  split <;> rename_i h10
  · simp [h127, h10]
  split <;> rename_i h172
  · simp [h127, h10, h172]
  split <;> rename_i h192
  · simp [h127, h10, h172, h192]
  split <;> rename_i h169 <;> simp [h127, h10, h172, h192, h169]

def classifyBranches (family : BitVec 64) (a : AddressBytes) : Bool :=
  if family = 4#64 then ipv4Branches a.firstByte a.secondByte
  else if a.first ≠ 0#64 then
    if a.firstByte &&& 0xfe#8 = 0xfc#8 then true
    else if a.firstByte = 254#8 then a.secondByte &&& 0xc0#8 == 0x80#8
    else false
  else if a.last = 0x0100000000000000#64 then true
  else if a.last.extractLsb' 0 32 = 0xffff0000#32 then ipv4Branches a.mappedFirst a.mappedSecond
  else false

private theorem ipv6_branch_eq (a : AddressBytes) :
    (if a.first ≠ 0#64 then
      if a.firstByte &&& 0xfe#8 = 0xfc#8 then true
      else if a.firstByte = 254#8 then a.secondByte &&& 0xc0#8 == 0x80#8 else false
    else if a.last = 0x0100000000000000#64 then true
    else if a.last.extractLsb' 0 32 = 0xffff0000#32 then ipv4LAN a.mappedFirst a.mappedSecond
    else false) = ipv6LAN a := by
  unfold ipv6LAN
  by_cases lo : a.first = 0#64
  · have firstByte : a.firstByte = 0 := by simp [AddressBytes.firstByte, lo]
    by_cases loopback : a.last = 0x0100000000000000#64
    · simp [lo, loopback]
    · by_cases mapped : a.last.extractLsb' 0 32 = 0xffff0000#32
      <;> simp [firstByte, lo, loopback, mapped]
  · have clear : (a.first == 0#64) = false := by simp [lo]
    rw [if_pos lo, clear]
    simp only [Bool.false_and, Bool.false_or, ← Bool.or_assoc]
    change (if a.firstByte &&& 0xfe#8 = 0xfc#8 then true
      else if a.firstByte = 254#8 then a.secondByte &&& 0xc0#8 == 0x80#8 else false) =
      (((a.firstByte == 252#8) || (a.firstByte == 253#8)) ||
        ((a.firstByte == 254#8) && decide (128 ≤ a.secondByte.toNat ∧ a.secondByte.toNat < 192)))
    rw [← uniqueLocal, ← linkLocal]
    by_cases ula : a.firstByte &&& 0xfe#8 = 0xfc#8 <;> by_cases fe : a.firstByte = 254#8
    all_goals simp [ula, fe]

theorem branches_reference (family : BitVec 64) (a : AddressBytes) :
    (if classifyBranches family a then (1 : BitVec 64) else 0) = reference family a := by
  unfold reference classifyBranches
  simp only [ipv4Branches_eq, ipv6_branch_eq, beq_iff_eq]
  rfl

end Discv5.IPLAN
