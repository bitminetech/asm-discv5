import Reference.Discv5ENREndpoint

namespace Discv5.ENREndpoint

theorem low_mask (flags : BitVec 64) (mask : BitVec 4) :
    flags &&& mask.zeroExtend 64 = ((flags.setWidth 4) &&& mask).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k fit
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, fit, decide_true,
    Bool.true_and]
  by_cases low : k < 4
  · simp [low]
  · simp [low, BitVec.getLsbD_of_ge mask k (by omega)]

theorem zeroExtend_eq (a b : BitVec 4) : (a.zeroExtend 64 == b.zeroExtend 64) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro same
    simpa [BitVec.zeroExtend] using congrArg (fun v : BitVec 64 => v.setWidth 4) same
  · exact congrArg _

theorem flags4 (flags : BitVec 64) :
    ((flags &&& 3#64) == 3#64) = (flags.getLsbD 0 && flags.getLsbD 1) := by
  have mask : 3#64 = (3#4).zeroExtend 64 := rfl
  rw [mask, low_mask, zeroExtend_eq]
  have bits : ∀ flags : BitVec 4, (flags &&& 3#4 == 3#4) = (flags.getLsbD 0 && flags.getLsbD 1) := by
    decide +kernel
  simpa only [BitVec.getLsbD_setWidth, show 0 < 4 by decide, show 1 < 4 by decide, decide_true,
    Bool.true_and] using bits (flags.setWidth 4)

theorem flags6 (flags : BitVec 64) :
    ((flags &&& 12#64) == 12#64) = (flags.getLsbD 2 && flags.getLsbD 3) := by
  have mask : 12#64 = (12#4).zeroExtend 64 := rfl
  rw [mask, low_mask, zeroExtend_eq]
  have bits : ∀ flags : BitVec 4, (flags &&& 12#4 == 12#4) = (flags.getLsbD 2 && flags.getLsbD 3) := by
    decide +kernel
  simpa only [BitVec.getLsbD_setWidth, show 2 < 4 by decide, show 3 < 4 by decide, decide_true,
    Bool.true_and] using bits (flags.setWidth 4)

theorem flag_zero (flags : BitVec 64) (bit : Fin 4) :
    (flags &&& (BitVec.ofNat 4 (2^bit.val)).zeroExtend 64 == 0#64) = !flags.getLsbD bit.val := by
  rw [low_mask, show 0#64 = (0#4).zeroExtend 64 by rfl, zeroExtend_eq]
  have bits : ∀ (f : BitVec 4) (b : Fin 4),
      (f &&& BitVec.ofNat 4 (2^b.val) == 0#4) = !f.getLsbD b.val := by decide +kernel
  simpa [BitVec.getLsbD_setWidth, bit.isLt] using bits (flags.setWidth 4) bit

end Discv5.ENREndpoint
