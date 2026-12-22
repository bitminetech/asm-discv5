import Proofs.Discv5IDVerifyX86Supplier

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.ARM64.Imported (caller_outside_delta)

variable {base : Val} {a : Authority} {outer : BorrowScope} {s : Cpu}

/-- The verifier runs in the caller's borrow scope, retaining the caller's
    protected bytes outside the verifier's stack and result slot. -/
structure Loan (base : Val) (a : Authority) (outer : BorrowScope) (s : Cpu) : Prop where
  entry : Invocation base a s
  held : ∀ p, (borrowScope base s).protected p → outer.protected p
  grants : ScopedAuthority outer a
  text : ProtectedCode base outer

theorem Loan.schedule (h : Loan base a outer s) (env : Environment outer) (tick : Nat)
    (actual : Mem) (agree : KeepsBorrowed outer s.mem.read actual.read)
    {events serial} (path : VerifyPath base a s events serial) :
    ∃ out, Interleaved base a env tick {s with mem := actual} events out ∧
      Published base s out ∧
      (∀ p, outer.protected p → ¬ (borrowScope base s).exclusive p →
        out.mem.read p = s.mem.read p) ∧
      events.length ≤ stepBound ∧
      ∀ e ∈ events, CallAccess outer (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem,run,cells,platform,safe⟩ :=
    path.interleave h.text h.grants env tick actual agree
  have post := h.entry.publish_result path.result platform (m := mem)
    (fun p hp => cells p (h.held p hp))
  refine ⟨{serial with mem := mem},run,post,?_,path.bounded.2,safe⟩
  intro p hp off
  apply (cells p hp).trans
  obtain ⟨u,finished,same⟩ := path.result
  have away : ¬stackFootprint s p :=
    fun hit => off (.inl ((h.entry.stack_bound.2.2 p).mp hit))
  have delta : 8 ≤ (p - s.regs.get .rcx).toNat :=
    caller_outside_delta _ post.capacity.1 p (fun hit => off (.inr hit))
  have cell : (byteView serial.mem).cells p = (byteView s.mem).cells p := by
    rw [finished.memory,Crypto.Secp256k1.Verify.answer_away _ _ _ _ delta,same p (fun hit => away (.inr hit))]
    simp only [byteView,Arm64.Memory.ofFn,framed_outside h.entry.initial p (fun hit => away (.inl hit))]
  simpa only [byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using cell

end Discv5.IDVerify.Supplier.X86_64
