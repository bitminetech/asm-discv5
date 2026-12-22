import ImportedProofs.Secp256k1Sign.WhoPermitRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 650000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}

def MarkerAccess (r : Runtime layout ordinary) (i : Input) :=
  ∀ j, find i = some j → r.reads (pointer i + 124) ∧
    (Access.read (pointer i + 124) .byte).permitted r.initial.mem = true

noncomputable def decisionState (r : Runtime layout ordinary) (i : Input) (n : RegisterMachine) :=
  dispatch i (returned r n)

def Tested (r : Runtime layout ordinary) (i : Input) (n z : RegisterMachine) : Prop :=
  ∃ y, r.localRun 17 n (returned r n) .found y ∧
    if (find i).isSome then
      r.localRun 18 y (foundTest.step (returned r n)) .pending z
    else z = y

structure Routed (r : Runtime layout ordinary) (p : Placement) (i : Input)
    (m n z : RegisterMachine) (xs : List RequestFind.RISCV64.Access) : Prop where
  entered : Entered r m
  grant : SearchGrant r p i m
  lookup : Arrived layout p r.link r.initial m i n xs
  tested : Tested r i n z
  running : Running r z (decisionState r i n)

private theorem run_tests (h : Running r n s) (pc : s.pc = r.initial.pc + 38)
    (result : s.reg 10 = pointer i) (access : MarkerAccess r i)
    (fits : i.layout.state.toNat + 245392 ≤ 2^64) :
    ∃ z, (∃ y, r.localRun 17 n s .found y ∧
      if (find i).isSome then r.localRun 18 y (foundTest.step s) .pending z else z = y) ∧
      Running r z (dispatch i s) := by
  obtain ⟨y,test,next⟩ := h.block 17 .found pc (by intro a ha; exact False.elim (List.not_mem_nil ha))
  change Running r y (foundTest.step s) at next
  cases f : find i with
  | none =>
    refine ⟨y,⟨y,test,?_⟩,?_⟩
    · simp only [Option.isSome,Bool.false_eq_true,↓reduceIte]
    · simp only [dispatch,f,Option.isSome,Bool.false_eq_true,↓reduceIte]
      exact next
  | some j =>
    obtain ⟨seen,allow⟩ := access j f
    have found : foundTest.step s = {s with pc := r.initial.pc + 42} := by
      have rc : s.reg 10#5 = pointer i := result
      rw [found_check _ r.initial.pc pc,rc,if_neg (show pointer i ≠ 0#64 from pointer_active f fits)]
    have ip : (foundTest.step s).pc = r.initial.pc + 42 := by rw [found]
    have data : SafeOperands (foundTest.step s) .pending := by
      intro a hit
      change a ∈ [Access.read ((foundTest.step s).reg 10 + 124) .byte] at hit
      have reg : (foundTest.step s).reg 10 = pointer i := by rw [found]; exact result
      rw [reg,List.mem_singleton] at hit
      rw [hit]
      exact next.byte _ seen allow
    obtain ⟨z,run,done⟩ := next.block 18 .pending ip data
    refine ⟨z,⟨y,test,?_⟩,?_⟩
    · simp only [Option.isSome,↓reduceIte]
      exact run
    · simp only [dispatch,f,Option.isSome,↓reduceIte]
      exact done

theorem Entered.route (first : Entered r m) (g : SearchGrant r p i m) (access : MarkerAccess r i)
    (arrived : Arrived layout p r.link r.initial m i n xs) :
    ∃ z, Routed r p i m n z xs := by
  obtain ⟨atTest,pc,result⟩ := first.resume g arrived
  obtain ⟨z,tests,done⟩ := run_tests atTest pc result access g.opening.valid.state.1
  exact ⟨z,first,g,arrived,tests,done⟩

end Discv5.OnWhoareyou.RISCV64
