import Proofs.Discv5ShellEndpointX86_64Branch
import Proofs.Discv5ShellEndpointReference

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline

set_option linter.unusedSimpArgs false
open Discv5.Bucket.X86_64 (readN_bit)

theorem readN_high (m : Mem) (p : Address) (n j : Nat) (above : 8*n ≤ j) :
    (m.readN p n).getLsbD j = false := by
  induction n generalizing p j with
  | zero => simp [Mem.readN]
  | succ n ih =>
    simp only [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have narrow := BitVec.getLsbD_of_ge (m.read p) j (by omega : 8 ≤ j)
    have tail := ih (p+1#64) (j-8) (by omega)
    simp [narrow, tail]

theorem narrow_read (m : Mem) (p : Address) (sz view : Size) (fits : sz.bits ≤ view.bits) :
    Value.trunc view (m.readSize sz p) = m.readSize sz p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  by_cases low : i < view.bits
  · exact Value.trunc_getLsbD_low _ _ _ low
  · have high : 8 * sz.bytes ≤ i := by
      have h : 8 * sz.bytes = sz.bits := by cases sz <;> decide
      omega
    rw [Value.trunc_getLsbD_high _ _ _ (by omega)]
    exact (readN_high m p _ i high).symm

theorem portSwapped (m : Mem) (p : Address) :
    Flags.rotResult .rol .w (Value.trunc .w (m.readSize .w p)) false 8 =
      (m.read p ++ m.read (p+1#64)).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  by_cases low : j < 8
  · have step := readN_bit m p 2 1 j (by decide) low (by omega)
    change (m.readSize .w p).getLsbD (8+j) = (m.read (p+1#64)).getLsbD j at step
    simp only [Flags.rotResult, Size.bits, Nat.reduceSub, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, Value.trunc_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append]
    simp [step, low, bound, show j < 16 by omega, show 8+j < 16 by omega, Nat.add_comm j 8]
  · by_cases inside : j < 16
    · have high := readN_bit m p 2 0 (j-8) (by decide) (by omega) (by omega)
      change (m.readSize .w p).getLsbD (0+(j-8)) =
        (m.read (p+0#64)).getLsbD (j-8) at high
      simp only [Nat.zero_add, BitVec.add_zero] at high
      simp only [Flags.rotResult, Size.bits, Nat.reduceSub, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, Value.trunc_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_append]
      simp [high, low, inside, bound, show j-8 < 16 by omega, show ¬ 8+j < 16 by omega]
    · rw [show Flags.rotResult .rol .w (Value.trunc .w (m.readSize .w p)) false 8 =
        Value.trunc .w ((Value.trunc .w (Value.trunc .w (m.readSize .w p)) <<< 8) |||
          (Value.trunc .w (Value.trunc .w (m.readSize .w p)) >>> (8 : Nat))) from rfl]
      rw [Value.trunc_getLsbD_high _ _ _ (by exact Nat.le_of_not_gt inside)]
      simp [BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_of_ge _ _ (show 16 ≤ j by omega), bound]

theorem portValue (profile : Profile) (s : Cpu) :
    Discv5.ENREndpoint.nativePort (udpPort (fields profile s)) =
      (s.mem.read (input s+2#64) ++ s.mem.read (input s+3#64)).zeroExtend 64 := by
  unfold Discv5.ENREndpoint.nativePort udpPort fields
  dsimp only
  generalize s.mem.read (input s + 2#64) = hi
  generalize s.mem.read (input s + 3#64) = lo
  change BitVec.ofNat 64 ((256 * hi.toNat + lo.toNat) % (2^16)) = _
  have hiFit := hi.isLt
  have loFit := lo.isLt
  rw [Nat.mod_eq_of_lt (by omega : 256 * hi.toNat + lo.toNat < 2^16)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64), BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt loFit, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : 256 * hi.toNat + lo.toNat < 2^64)]
  omega


end Discv5.ShellEndpoint.X86_64
