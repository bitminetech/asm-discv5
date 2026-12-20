import ImportedProofs.Secp256k1Sign.SetupX86_64

namespace Discv5.IDSign.X86_64
open Crypto.Secp256k1.Sign.X86_64
open Crypto.Baseline (BorrowScope CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_outside_delta)
open X86 Crypto.X86_64
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference

/-- A call inside Discovery uses the enclosing function's grants. The
    supplier Invocation supplies the native paths and their result proofs. -/
structure Nested (fast : Bool) (os : Crypto.Secp256k1.SignImage.X86_64.System) (base : BitVec 64) where
  cpu : Cpu
  authority : Crypto.Baseline.Authority
  invocation : Invocation fast os base authority cpu
  text : ProtectedCode os base (borrowScope fast os base cpu)

variable {fast os base} {c : Nested fast os base} {scope : BorrowScope}

/-- The caller keeps its frame protected during the nested signing trace. -/
structure Loan (c : Nested fast os base) (scope : BorrowScope) : Prop where
  held : ∀ p, (borrowScope fast os base c.cpu).protected p → scope.protected p
  grants : ScopedAuthority scope c.authority

theorem Loan.text (h : Loan c scope) : ProtectedCode os base scope := by
  exact ⟨fun f k hk => h.held _ (c.text.parent f k hk),
    fun f k hk => h.held _ (c.text.product f k hk),
    fun f k hk => h.held _ (c.text.inverse f k hk),
    fun j k hk => h.held _ (c.text.field j k hk)⟩

def Preserved (c : Nested fast os base) (scope : BorrowScope) (out : Cpu) :=
  ∀ p, scope.protected p → ¬ (borrowScope fast os base c.cpu).exclusive p →
    (byteView out.mem).cells p = (byteView c.cpu.mem).cells p

theorem Loan.schedule (h : Loan c scope) (env : Environment scope) (tick : Nat)
    {events serial} (path : SignPath fast os base c.authority c.cpu events serial)
    (cert : SignResult c.cpu serial) :
    ∃ out, Interleaved fast os base c.authority env tick c.cpu events out ∧
      Published fast os base c.cpu out ∧ Preserved c scope out ∧
      events.length ≤ instructionBudget fast os base ∧
      ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem,run,cells,platform,safe⟩ :=
    path.interleave h.text h.grants env tick c.cpu.mem (KeepsBorrowed.refl _ _)
  have post := c.invocation.publish_result cert platform (m := mem)
    (fun p hp => cells p (h.held p hp))
  refine ⟨{serial with mem := mem},run,post,?_,path.bounded,safe⟩
  intro p hp off
  have cell : (byteView mem).cells p = (byteView serial.mem).cells p := by
    simp only [byteView,Arm64.Memory.ofFn,cells p hp]
  apply cell.trans
  exact cert.outside _ (fun hit => off (.inl ((c.invocation.stack_bound.2.2 p).mp hit)))
    (caller_outside_delta _ post.capacity.1 p (fun hit => off (.inr hit)))

end Discv5.IDSign.X86_64
