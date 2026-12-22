import Reference.Discv5StepValidation

namespace Discv5.Step

/-- ARM64 and x86-64 subtract the header and fixed action budget in two
    stages. Both underflow branches exit before entering the commit phase. -/
def splitCapacity (size count : Word) : Prop :=
  24#64 ≤ size ∧ 32768#64 ≤ size - 24#64 ∧ count ≤ (size - 24#64 - 32768#64) >>> 14

/-- RISC-V combines the fixed costs before comparing the slot count. -/
def combinedCapacity (size count : Word) : Prop :=
  32792#64 ≤ size ∧ count ≤ (size - 32792#64) >>> 14

theorem split_capacity (size count : Word) :
    splitCapacity size count ↔ room count.toNat ≤ size.toNat := by
  unfold splitCapacity room
  by_cases hdr : 24#64 ≤ size
  · rw [and_iff_right hdr]
    by_cases fixed : 32768#64 ≤ size - 24#64
    · rw [and_iff_right fixed,BitVec.le_def,BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow,BitVec.toNat_sub_of_le fixed,BitVec.toNat_sub_of_le hdr]
      change count.toNat ≤ (size.toNat - 24 - 32768) / 16384 ↔ _
      change 32768 ≤ (size - 24#64).toNat at fixed
      rw [BitVec.toNat_sub_of_le hdr] at fixed
      change 32768 ≤ size.toNat - 24 at fixed
      omega
    · simp only [fixed,false_and,false_iff]
      change ¬32768 ≤ (size - 24#64).toNat at fixed
      rw [BitVec.toNat_sub_of_le hdr] at fixed
      change ¬32768 ≤ size.toNat - 24 at fixed
      omega
  · rw [iff_false_intro hdr,false_and,false_iff]
    change ¬24 ≤ size.toNat at hdr
    omega

theorem combined_capacity (size count : Word) :
    combinedCapacity size count ↔ room count.toNat ≤ size.toNat := by
  unfold combinedCapacity room
  by_cases fixed : 32792#64 ≤ size
  · rw [and_iff_right fixed,BitVec.le_def,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,BitVec.toNat_sub_of_le fixed]
    change count.toNat ≤ (size.toNat - 32792) / 16384 ↔ _
    change 32792 ≤ size.toNat at fixed
    omega
  · rw [iff_false_intro fixed,false_and,false_iff]
    change ¬32792 ≤ size.toNat at fixed
    omega

theorem Checked.counter {b p n es} (h : Checked b p n es) (fit : n < 2^64) :
    (BitVec.ofNat 64 es.length).toNat = es.length := by
  have bound := h.extent.2.1
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem checked_capacity {b n es} (h : Checked b 0 n es) (fit : n < 2^64)
    {scratch : Nat} (available : 65536 ≤ scratch) (size : Word) :
    let count := BitVec.ofNat 64 es.length
    (splitCapacity size count ↔ preflight scratch b n size.toNat = .ready es) ∧
    (combinedCapacity size count ↔ preflight scratch b n size.toNat = .ready es) := by
  simp only [split_capacity,combined_capacity,h.counter fit,ready_iff,available,h,true_and,and_self]

end Discv5.Step
