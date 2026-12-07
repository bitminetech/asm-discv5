import Proofs.Discv5ENRTextDecodeRISCV64TraceCore
import Proofs.Discv5ENRTextDecodeRISCV64Call

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer)

/-- The witnessed native steps before the function leaves its linked image.
The instruction PCs are recorded from the machine before each pinned fetch. -/
inductive NativeSteps (base : Address) : Machine → List Address → Machine → Prop where
  | done (s : Machine) : NativeSteps base s [] s
  | snoc {s t u : Machine} {pc : Address} {pcs : List Address} :
      NativeSteps base s pcs t → t.regs.get? .PC = some pc →
      (textRegion base).Contains pc → retireFetched.run t = .ok true u →
      NativeSteps base s (pcs ++ [pc]) u

theorem native_history {base : Address} {s t : Machine} {steps : Nat}
    (run : RunsFor base steps s t) :
    ∃ pcs, pcs.length = steps ∧ NativeSteps base s pcs t := by
  induction run with
  | done => exact ⟨[],rfl,.done _⟩
  | snoc _ step ih =>
    obtain ⟨pcs,length,earlier⟩ := ih
    obtain ⟨⟨pc,atPC,inside⟩,actual⟩ := retireWithin_sound step
    exact ⟨pcs ++ [pc],by simp [length],.snoc earlier atPC inside actual⟩

theorem history_inside {base : Address} {s t : Machine} {pcs : List Address}
    (trace : NativeSteps base s pcs t) :
    ∀ pc ∈ pcs, (textRegion base).Contains pc := by
  induction trace with
  | done => simp
  | snoc _ _ inside _ ih =>
    intro pc member
    rcases List.mem_append.mp member with before | last
    · exact ih pc before
    · rw [List.mem_singleton] at last
      exact last.symm ▸ inside

theorem RunsFor.split_at {base : Address} {s t : Machine} {n : Nat}
    (run : RunsFor base n s t) (k : Nat) (fit : k ≤ n) :
    ∃ u, RunsFor base k s u ∧ RunsFor base (n-k) u t := by
  induction run with
  | done =>
    have zero : k = 0 := Nat.eq_zero_of_le_zero fit
    subst k
    exact ⟨_,.done _,.done _⟩
  | @snoc initial middle final n before last ih =>
    by_cases same : k = n+1
    · subst k
      exact ⟨final,.snoc before last,by rw [Nat.sub_self]; exact .done _⟩
    · obtain ⟨u,early,late⟩ := ih (by omega)
      have count : n+1-k = (n-k)+1 := by omega
      rw [count]
      exact ⟨u,early,.snoc late last⟩

theorem RunsFor.started_inside {base : Address} {s t : Machine} {n : Nat}
    (run : RunsFor base n s t) (positive : 0 < n) :
    ∃ pc, s.regs.get? .PC = some pc ∧ (textRegion base).Contains pc := by
  induction run with
  | done => omega
  | @snoc _ _ _ n earlier last ih =>
    by_cases z : n = 0
    · subst n
      cases earlier
      exact (retireWithin_sound last).1
    · exact ih (Nat.pos_of_ne_zero z)

theorem RunsFor.single_exit {base link : Address} {s t u : Machine} {n k : Nat}
    (left : RunsFor base n s t) (right : RunsFor base k s u)
    (leftPC : t.regs.get? .PC = some link) (rightPC : u.regs.get? .PC = some link)
    (outside : ¬ (textRegion base).Contains link) : n = k ∧ t = u := by
  have impossible {a b : Machine} {i j : Nat}
      (aRun : RunsFor base i s a) (bRun : RunsFor base j s b)
      (aPC : a.regs.get? .PC = some link) (less : i < j) : False := by
    obtain ⟨middle,start,rest⟩ := bRun.split_at i (by omega)
    have same := start.deterministic aRun
    subst middle
    obtain ⟨pc,pcEq,inside⟩ := rest.started_inside (by omega)
    rw [aPC] at pcEq
    exact outside (Option.some.inj pcEq ▸ inside)
  have count : n = k := by
    cases Nat.lt_trichotomy n k with
    | inl less => exact (impossible left right leftPC less).elim
    | inr atleast =>
      cases atleast with
      | inl same => exact same
      | inr more => exact (impossible right left rightPC more).elim
  subst k
  exact ⟨rfl,left.deterministic right⟩

theorem replay_first_return {p : Placement} {s : Machine} {base input output link capacity : Address}
    {bytes : List (BitVec 8)} (grant : FunctionalGrant p s base input output link capacity bytes)
    (caller : ¬ (textRegion base).Contains link) :
    let result := reference bytes capacity.toNat
    ∃ pcs final, pcs.length ≤ 44 * bytes.length + 80 ∧ NativeSteps base s pcs final ∧ link ∉ pcs ∧
      final.regs.get? .PC = some link ∧ final.regs.get? .x2 = some (stackPointer s) ∧
      final.regs.get? .x10 = some result.status ∧
      final.mem = callerMemory p (spilled p s base 13).mem output result ∧ SavedPreserved s final := by
  obtain ⟨steps,bound,final,run,pc,sp,status,mem,saved⟩ := replay_reference grant
  obtain ⟨pcs,length,history⟩ := native_history run
  exact ⟨pcs,final,by rw [length]; exact bound,history,fun arrives => caller (history_inside history link arrives),
    pc,sp,status,mem,saved⟩

end Discv5.ENRTextDecode.RISCV64
