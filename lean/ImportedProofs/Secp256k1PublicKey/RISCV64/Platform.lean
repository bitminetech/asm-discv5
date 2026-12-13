import ImportedProofs.Secp256k1PublicKey.RISCV64.PeerSuccess

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)

private def registerTarget : Op → Option Reg
  | .core op => op.registerTarget
  | .orImmediate dst .. => some dst

private theorem op_keeps_register (s : CPU) (op : Op) (r : Reg)
    (kept : registerTarget op ≠ some r) : (op.step s).reg r = s.reg r := by
  cases op with
  | core op => exact op.keeps_register s r kept
  | orImmediate dst src imm =>
    have separate : dst ≠ r := fun same => kept (congrArg some same)
    change (((s.advance 4).put dst _).reg r) = s.reg r
    rw [Crypto.RISCV64.reg_put]
    split
    · rename_i zero
      subst r
      exact (Crypto.RISCV64.reg_zero s).symm
    · split
      · rename_i same
        exact False.elim (separate same.symm)
      · rfl

private theorem keeps_register (ops : List Op) (s : CPU) (r : Reg)
    (kept : ∀ op ∈ ops, registerTarget op ≠ some r) : (executeWrapper ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    exact (ih (op.step s) (fun k h => kept k (List.mem_cons_of_mem _ h))).trans
      (op_keeps_register s op r (kept op List.mem_cons_self))

set_option maxRecDepth 25000 in
theorem rejection_platform (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (executeWrapper rejectionOps s).reg r = s.reg r := by
  apply keeps_register
  rcases platform with rfl | rfl <;> decide +kernel

set_option maxRecDepth 25000 in
theorem success_prefix_platform (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (executeWrapper throughMultiply s).reg r = s.reg r := by
  apply keeps_register
  rcases platform with rfl | rfl <;> decide +kernel

theorem affine_arguments_platform (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (executeWrapper throughAffine s).reg r = s.reg r := by
  apply keeps_register
  rcases platform with rfl | rfl <;> decide +kernel

set_option maxRecDepth 25000 in
theorem publication_platform (s : CPU) (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (executeWrapper successExitOps s).reg r = s.reg r := by
  apply keeps_register
  rcases platform with rfl | rfl <;> decide +kernel

theorem success_platform_preserved {base : Addr} {s mulOut affineOut : CPU}
    {inv : MulInvocation (mulBase base)} (mul : MulReturned inv mulOut)
    (state : inv.cpu = executeWrapper throughMultiply s)
    (affine : AffineResult (enterAffine mulOut) affineOut)
    (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (executeWrapper successExitOps affineOut).reg r = s.reg r := by
  have a : affineOut.reg r = (executeWrapper throughAffine mulOut).reg r := by
    rw [throughAffine_state]
    exact affine.globals r platform
  have p := mul.platform r platform
  rw [state] at p
  exact (publication_platform affineOut r platform).trans
    (a.trans ((affine_arguments_platform mulOut r platform).trans (p.trans (success_prefix_platform s r platform))))

end Discv5.Imported.Secp256k1PublicKey.RISCV64
