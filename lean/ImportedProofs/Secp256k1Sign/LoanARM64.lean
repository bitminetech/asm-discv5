import ImportedProofs.Secp256k1Sign.SetupARM64

namespace Discv5.IDSign.ARM64
open Crypto.Secp256k1.Sign.ARM64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_outside_delta BorrowEnvironment observedAccessEvent)

set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference

/-- A call inside Discovery uses the enclosing function's grants. The
    supplier Invocation supplies the native paths and their result proofs. -/
structure Nested (fast : Bool) (os : Crypto.Secp256k1.SignImage.ARM64.System) (base : BitVec 64) where
  cpu : Arm64.State
  authority : Crypto.Baseline.Authority
  fpcr : BitVec 32
  invocation : Invocation fast os base authority cpu

variable {fast os base} {c : Nested fast os base} {scope : BorrowScope}

/-- The caller keeps its frame protected during the nested signing trace. -/
structure Loan (c : Nested fast os base) (scope : BorrowScope) : Prop where
  held : ∀ p, (borrowScope fast os base c.cpu).protected p → scope.protected p
  grants : ScopedPermissions scope c.cpu.mem

theorem Loan.text (h : Loan c scope) : ProtectedCode fast os base scope := by
  exact ⟨fun p hp => h.held p (.inl (.inl (.inl hp)))⟩

def Preserved (c : Nested fast os base) (scope : BorrowScope) (out : Arm64.State) :=
  ∀ p, scope.protected p → ¬ (borrowScope fast os base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem Loan.schedule (h : Loan c scope) (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
    (actual : Arm64.State) (cpu : Crypto.ARM64.Imported.CPUProjection c.cpu = Crypto.ARM64.Imported.CPUProjection actual)
    (cells : Crypto.ARM64.Imported.SameCellsOn scope.protected c.cpu.mem actual.mem)
    {events serial} (path : SignPath fast os base c.authority c.fpcr c.cpu events serial)
    (cert : SignResult c.cpu serial) :
    ∃ out, Interleaved fast os base c.authority env tick actual events out ∧
      Published fast os base c.cpu out ∧ Preserved c scope out ∧
      events.length ≤ instructionBudget fast os base ∧
      ∀ e ∈ events, CallAccess scope (observedAccessEvent e) := by
  obtain ⟨out,run,⟨regs,cells⟩,_,safe⟩ :=
    path.interleave h.text h.grants env tick actual cpu cells
  have post := c.invocation.publish_result cert path.system_frame regs
    (fun p hp => cells p (h.held p hp))
  refine ⟨out,run,post,?_,path.bounded,safe⟩
  intro p hp off
  apply (cells p hp).symm.trans
  exact cert.outside _ (fun hit => off (.inl ((c.invocation.stack_bound.2.2 p).mp hit)))
    (caller_outside_delta _ post.capacity.1 p (fun hit => off (.inr hit)))

end Discv5.IDSign.ARM64
