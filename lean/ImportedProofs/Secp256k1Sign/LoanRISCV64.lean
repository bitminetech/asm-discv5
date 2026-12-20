import ImportedProofs.Secp256k1Sign.ReturnRISCV64

namespace Discv5.IDSign.RISCV64
open Crypto.Secp256k1.Sign.RISCV64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.RISCV64
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference

variable {base} {c : SailCall base} {scope : BorrowScope}

/-- The caller keeps its frame protected during the nested signing trace. -/
structure Loan (c : SailCall base) (scope : BorrowScope) : Prop where
  held : ∀ p, (borrowScope base c.cpu).protected p → scope.protected p
  grants : ScopedPermissions scope c.cpu.mem

theorem Loan.text (h : Loan c scope) : ProtectedCode base scope := by
  exact ⟨fun f k hk => h.held _ (c.text.parent f k hk),
    fun f k hk => h.held _ (c.text.product f k hk),
    fun f k hk => h.held _ (c.text.inverse f k hk),
    fun j active k hk => h.held _ (c.text.field j active k hk)⟩

def Preserved (c : SailCall base) (scope : BorrowScope) (out : CPU) :=
  ∀ p, scope.protected p → ¬ (borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem Loan.schedule (h : Loan c scope) (env : MemorySchedule scope.protected) (tick : Nat)
    {child events result} (witness : c.Execution child events result) :
    ∃ out, Interleaved base env tick c.cpu events out ∧
      Published base c.cpu out ∧ Preserved c scope out ∧
      events.length ≤ instructionBudget base ∧
      ∀ e ∈ events, ∀ b ∈ e, CallAccess scope (memoryEvent b) := by
  obtain ⟨serial,path,cert⟩ := witness.1
  obtain ⟨out,run,agree,_,safe⟩ :=
    path.interleave h.text h.grants env tick (BorrowAgreement.refl _ _)
  have post := c.invocation.publish_result cert (path.system_frame c.loaded).2
    (u := out) ⟨agree.pc,agree.registers,fun p hp => agree.memory p (h.held p hp)⟩
  refine ⟨out,run,post,?_,path.bounded,safe⟩
  intro p hp off
  apply (agree.memory p hp).symm.trans
  exact cert.outside _ (fun hit => off (.inl ((c.invocation.stack_bound.2.2 p).mp hit)))
    (caller_outside_delta _ post.capacity.1 p (fun hit => off (.inr hit)))

end Discv5.IDSign.RISCV64
