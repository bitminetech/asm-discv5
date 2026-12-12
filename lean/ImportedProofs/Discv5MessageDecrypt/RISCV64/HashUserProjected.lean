import ImportedProofs.Discv5SendWhoareyouRISCV64.UserProjected
import Proofs.AES128GHASH.RISCV64.ScheduledReplay
import Proofs.AES128GHASH.RISCV64.SailLiveMask

namespace Discv5.MessageDecrypt.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (GhashOp execMask maskAST)
open Crypto.AES128CTR.RISCV64 (validAES)
open Discv5.Reseed.RISCV64
open Discv5.SendWhoareyou.RISCV64 (aesProjected userRegisters)

set_option maxRecDepth 60000
set_option maxHeartbeats 5500000

/-- Decode the GHASH-local arithmetic shift separately, and delegate the
remaining operations to the shared AES projection. -/
def ghashUserProject (decoded : Nat × instruction) : Option GhashOp :=
  match decoded with
  | (width, .SHIFTIOP (amount, .Regidx source, .Regidx target, .SRAI)) =>
    if width = 4 ∧ amount = 63#6 ∧ source = 14#5 ∧ target = 30#5 then some .mask else none
  | other => (aesInstruction other).map .aes

def ghashUserValid : GhashOp → Bool
  | .mask => true
  | .aes op => validAES op

theorem ghash_mask_virtual {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) :
    VirtualRetires layout m 4 maskAST (execMask s) :=
  userRegisters view rfl
    (retireGprEffects m s view.regs 4 maskAST 30#5 _
      (run_SHIFTIOP _ s (view.regs.next _) 30#5 14#5 63#6 .SRAI))

theorem ghash_projected_virtual {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : instruction} {op : GhashOp}
    (even : s.pc.toNat % 2 = 0) (valid : ghashUserValid op = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projection : ghashUserProject (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  cases op with
  | mask =>
    unfold ghashUserProject at projection
    split at projection
    next =>
      split at projection
      · have same : ast = maskAST := by
          simp_all only [GhashOp.width, Prod.mk.injEq, true_and, maskAST]
        rw [same]
        exact ghash_mask_virtual view
      · contradiction
    next h => cases aesInstruction (GhashOp.mask.width, ast) <;> simp at projection
  | aes inner =>
    have projected : aesInstruction (inner.width, ast) = some inner := by
      unfold ghashUserProject at projection
      split at projection
      · split at projection <;> simp at projection
      · simpa [GhashOp.width] using projection
    exact aesProjected view even valid profile data permissions projected

#print axioms ghash_projected_virtual
end Discv5.MessageDecrypt.RISCV64
