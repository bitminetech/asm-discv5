import Proofs.Discv5IDVerifyARM64SupplierRegion
import Proofs.Discv5IDVerifyARM64SupplierBorrow
import Proofs.Discv5IDVerifyARM64SupplierTrace

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)
open Crypto.Secp256k1.Verify.ARM64 (borrowScope privateStack keyBuffer signatureBuffer
  messageBuffer resultBuffer)
open Discv5.IDVerify.ARM64
open Discv5.MessageDecrypt.ARM64 (ChildBorrow viewMemory viewMemory_refines viewMemory_scoped)

set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

variable {layout : LinkLayout} {s t : State}

/-- The verifier now reads through the end of the half-order at 0x1420.
    Include that extent in the shared loan without changing any writable byte. -/
def callerScope (layout : LinkLayout) (s : State) : BorrowScope where
  shared p := (callScope layout s).shared p ∨ (region (verifyAddress s.pc layout)).Contains p
  exclusive := (callScope layout s).exclusive

theorem caller_borrow (entry : CallerEntry layout s) (regs : VerifyRegisters s t layout)
    (ok : (region (verifyAddress s.pc layout)).Valid) :
    ChildBorrow (callerScope layout s) (borrowScope (verifyAddress s.pc layout) t) := by
  have low : privateStack t = regionSlice (stack s) 0 1856 := by
    unfold privateStack stack stackRegion regionSlice
    rw [regs.sp,BitVec.sub_sub,BitVec.add_zero]
    rfl
  have valid := entry.stackGrant.toReadable.valid
  have owns p (hit : (borrowScope (verifyAddress s.pc layout) t).exclusive p) :
      (callerScope layout s).exclusive p := by
    rcases hit with work|result
    · exact .inl (regionSlice_inside _ 0 1856 valid (by change 0 + 1856 ≤ 2144; decide)
        p (low ▸ work))
    · rw [resultBuffer,regs.output] at result
      exact .inr result
  refine ⟨?_,owns⟩
  intro p hit
  rcases hit with (code|table|key|digest|sig)|write
  · exact .inl (.inr (text_inside ok code))
  · exact .inl (.inr (table_inside ok table))
  · rw [keyBuffer,regs.key] at key
    apply Or.inl
    apply Or.inl
    iterate 7 apply Or.inr
    exact .inl key
  · rw [messageBuffer,regs.digest] at digest
    have h : (digestBuffer s).Contains p := digest
    exact .inr (.inl (regionSlice_inside _ 2016 32 valid (by change 2016 + 32 ≤ 2144; decide)
      p (digestWindow s ▸ h)))
  · rw [signatureBuffer,regs.signature] at sig
    apply Or.inl
    apply Or.inl
    iterate 9 apply Or.inr
    exact .inl (regionSlice_inside (callerHeader s) 96 64 entry.headerGrant.valid
      (by change 96 + 64 ≤ 1064; decide) p sig)
  · exact .inr (owns p write)

noncomputable def project (base : Addr) (s : State) :=
  s.setMem (viewMemory (borrowScope base s) s.mem)

theorem projected_scope (base : Addr) (s : State) :
    borrowScope base (project base s) = borrowScope base s := by
  cases s
  rfl

abbrev Invocation := Crypto.Secp256k1.Verify.ARM64.Invocation
abbrev VerifyCall := Crypto.Secp256k1.Verify.ARM64.Call

noncomputable def projectedCall {base : Addr} (fpcr : BitVec 32)
    (ready : Invocation base (project base t)) : VerifyCall base :=
  ⟨_,fpcr,ready,by rw [projected_scope]; exact viewMemory_scoped _ _⟩

theorem projected_loan (entry : CallerEntry layout s) (regs : VerifyRegisters s t layout)
    (ok : (region (verifyAddress s.pc layout)).Valid)
    (eager : ∀ p, (callerScope layout s).protected p → t.mem.isLazyFree p = false)
    (fpcr : BitVec 32)
    (ready : Invocation (verifyAddress s.pc layout) (project (verifyAddress s.pc layout) t)) :
    Loan (callerScope layout s) (projectedCall fpcr ready) t := by
  have h := caller_borrow entry regs ok
  constructor
  · simp only [projectedCall,projected_scope]
    exact h
  · cases t; rfl
  · simp only [projectedCall,projected_scope]
    exact viewMemory_refines _ _ (fun p hp => eager p (h.protects p hp))

end Discv5.IDVerify.Supplier.ARM64
