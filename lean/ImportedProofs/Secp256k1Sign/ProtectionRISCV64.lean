import ImportedProofs.Secp256k1Sign.BudgetRISCV64

namespace Discv5.IDSign.RISCV64.Linux
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite nativeObservation)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (user_step_loan UserPeerTrace)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {parent : BorrowScope} {m out : RegisterMachine} {peers events asts}

theorem MacRetired.window {s t : CPU} {e : List Access} {ast : instruction}
    (step : MacRetired base s e t ast) :
    (s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true) ∧ ∃ op : Crypto.X25519.Invert.RISCV64.Op, e = op.accesses s := by
  cases step with
  | @localOp r op ast _ _ window _ =>
    exact ⟨window,.core (.core (.core (.core op))),rfl⟩
  | @digest i ast _ window _ =>
    exact ⟨window,.core (.core (.core (.core (.scalar i)))),rfl⟩

def Borrowed (parent : BorrowScope) (events : List (List Access)) :=
  ∀ step ∈ events, ∀ a ∈ step, CallAccess parent (memoryEvent a)

def Protected (parent : BorrowScope) (events : List (List Access)) :=
  ∀ step ∈ events, ∀ a ∈ step, ∀ b ∈ nativeObservation a, CallAccess parent (memoryEvent b)

theorem MacTrace.protected_access
    (trace : MacTrace base layout ordinary m peers events asts out)
    (seen : ∀ a, layout.observed a → parent.protected a)
    (owns : Borrowed parent events) : Protected parent events := by
  induction trace with
  | nil => intro e h;exact (List.not_mem_nil h).elim
  | cons _ fetch decoded _ _ _ _ _ ih =>
    intro e member a listed b actual
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨exec,op,rfl⟩ := decoded.window
      exact user_step_loan (op := op) seen fetch exec.1 exec.2 (owns _ List.mem_cons_self) listed actual
    · exact ih (fun u hu => owns u (List.mem_cons_of_mem _ hu)) e later a listed b actual

theorem Trace.protected_access
    (trace : Trace base layout ordinary m peers events asts out)
    (seen : ∀ a, layout.observed a → parent.protected a)
    (owns : Borrowed parent events) : Protected parent events := by
  induction trace with
  | curve run _ => exact run.native_loan seen owns
  | mac run => exact run.protected_access seen owns
  | join _ _ left right =>
    intro e member
    rcases List.mem_append.mp member with first | last
    · exact left (fun u hu => owns u (List.mem_append_left _ hu)) e first
    · exact right (fun u hu => owns u (List.mem_append_right _ hu)) e last

end Discv5.IDSign.RISCV64.Linux
