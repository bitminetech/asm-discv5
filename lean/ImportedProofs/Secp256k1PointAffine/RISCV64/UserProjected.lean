import ImportedProofs.Secp256k1PointAffine.RISCV64.Replay
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserProjected
import Proofs.X25519Invert.RISCV64SailRetire

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction valid sail_shift_right)
open Discv5.Reseed.RISCV64
open Discv5.SendWhoareyou.RISCV64 (aesProjected userRegisters)

set_option maxRecDepth 60000

private theorem user_shift_right {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (dst src count : Reg) :
    VirtualRetires layout m 4 (.RTYPE (.Regidx count, .Regidx src, .Regidx dst, .SRL))
      ((Op.shiftRight dst src count).step s) :=
  userRegisters view rfl
    (retireGprEffects m s view.regs 4 _ dst _
      (sail_shift_right (setNextPC m (s.advance 4).pc) s (view.regs.next _) dst src count))

private theorem user_core_valid {op : Crypto.AES128CTR.RISCV64.Op} (good : valid (.core op) = true) :
    Crypto.AES128CTR.RISCV64.validAES op = true := by
  cases op <;> first | exact good | contradiction

theorem affine_projected_user {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : LeanRV64D.instruction} {op : Op}
    (even : s.pc.toNat % 2 = 0) (legal : valid op = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projected : callerInstruction (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize w : op.width = bytes at profile data projected ⊢
  unfold callerInstruction at projected
  simp only at projected
  split at projected
  next count src dst =>
    obtain rfl := Option.some.inj projected
    cases count; cases src; cases dst
    subst bytes
    exact user_shift_right view _ _ _
  next =>
    cases h : aesInstruction (bytes, ast) with
    | none => simp [h] at projected
    | some inner =>
      have same : Op.core inner = op := by simpa [h] using projected
      subst op
      subst bytes
      exact aesProjected view even (user_core_valid legal) profile data permissions h

end Discv5.Imported.Secp256k1PointAffine.RISCV64
