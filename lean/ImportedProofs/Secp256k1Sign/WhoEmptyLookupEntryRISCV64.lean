import ImportedProofs.Secp256k1Sign.WhoEmptyShapeRISCV64
import ImportedProofs.Secp256k1Sign.WhoFind

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Discv5.RequestFind.RISCV64
open Discv5.RISCV64.LinuxRAM (Span)
open Discv5.LogDistance.RISCV64 (link)

variable {m : RegisterMachine} (h : AtLookup m)
include h

theorem AtLookup.lookup : Entry placement m 2089616 := by
  have back : link m = 2097190 := by
    unfold link
    rw [h.ret]
    rfl
  have ctx : (RequestFind.RISCV64.context m).toNat % 8 = 0 := by rw [h.context]; decide
  have ctxSpan : Span (contextLoan m) (RequestFind.RISCV64.context m) 8 := by
    unfold contextLoan
    rw [h.context]
    intro i hi
    unfold Discv5.Baseline.Region.Contains
    interval_cases i <;> decide +kernel
  have stack := h.stackPointer
  have arg : scratch m = 393216 := by unfold scratch; rw [h.arg]; rfl
  refine ⟨h.pc, by decide, by unfold Discv5.Baseline.Region.Valid; decide,
    by unfold Discv5.Baseline.Region.Valid; decide, by decide, h.caller, h.child, ?_,
    stack.symm ▸ h.stack, ?_, ?_, h.apart, ?_, ?_, ?_, ?_, ?_,ctx,?_,?_,?_,?_,h.saved,?_⟩
  · intro q cmp f
    have lo : 2089616 ≤ q.toNat := f.1
    have hi : q.toNat < 2083204 := cmp.2
    omega
  · rw [stack]; decide
  · rw [stack]; decide
  · rw [arg]; exact h.arg
  · rw [h.needle]; exact h.nonce
  · rw [arg]; decide
  · rw [h.contextValue]; decide
  · unfold needleLoan
    rw [h.needle]
    unfold Discv5.Baseline.Region.Valid
    decide
  · rw [back]; exact h.ret
  · rw [back]; decide
  · rw [back]; change 1048576 ≤ 2097190 ∧ 2097190 < 4194304; decide
  · rw [back]
    constructor
    · rintro (a|a)
      · exact (by unfold Discv5.Baseline.Region.Contains; decide : ¬(callerCode 2089616).Contains 2097190) a
      · exact (by unfold Discv5.Baseline.Region.Contains; decide : ¬(calleeCode 2089616).Contains 2097190) a
    · intro i hi hit
      have upper := (h.stackRange _ hit).2
      rw [BitVec.toNat_add,BitVec.toNat_ofNat] at upper
      change (2097190 + i % 2^64) % 2^64 < 917504 at upper
      omega
  · apply boundary h.board h.ram codeRange _ _ ctxSpan ctx h.apart
    · intro a grant
      exact Nat.lt_trans (h.dataRange a grant) (by decide : 459000 < total)
    · intro a grant
      exact Nat.lt_trans (h.stackRange a grant).2 (by decide : 917504 < 1048576)

end Discv5.OnWhoareyou.RISCV64.Example
