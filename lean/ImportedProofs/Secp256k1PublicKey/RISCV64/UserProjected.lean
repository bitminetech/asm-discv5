import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserProjected
import Models.RISCV64SailRegistersALU

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.SendWhoareyou.RISCV64 (userRegisters)

def Op.valid : Op → Bool
  | .core inner => Crypto.X25519.Invert.RISCV64.valid inner
  | .orImmediate .. => true

private theorem user_or_immediate {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (dst src : Reg) (imm : BitVec 12) :
    VirtualRetires layout m 4 (.ITYPE (imm, .Regidx src, .Regidx dst, .ORI))
      ((Op.orImmediate dst src imm).step s) :=
  userRegisters view rfl
    (retireGprEffects m s view.regs 4 _ dst _
      (run_ITYPE (setNextPC m (s.advance 4).pc) s (view.regs.next _) dst src imm .ORI))

set_option maxRecDepth 60000 in
theorem wrapper_projected_user {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : instruction} {op : Op}
    (even : s.pc.toNat % 2 = 0) (legal : op.valid = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projected : callerInstruction (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize w : op.width = bytes at profile data projected ⊢
  unfold callerInstruction at projected
  simp only at projected
  split at projected
  next imm src dst =>
    obtain rfl := Option.some.inj projected
    cases src
    cases dst
    subst bytes
    exact user_or_immediate view _ _ _
  next =>
    cases h : Crypto.X25519.Invert.RISCV64.callerInstruction (bytes, ast) with
    | none => simp [h] at projected
    | some inner =>
      have same : Op.core inner = op := by simpa [h] using projected
      subst op
      subst bytes
      exact Secp256k1PointAffine.RISCV64.affine_projected_user view even legal profile data permissions h

end Discv5.Imported.Secp256k1PublicKey.RISCV64
