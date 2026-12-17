import ImportedProofs.Discv5LookupStart.RISCV64Pass
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure DoneArgs (l : Layout) (initial : Machine) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (source initial)
  third : s.regs.get? .x12 = some 0

theorem emit_handoff (_o : Start p base l i book d code initial) (h : Pinned p base l code initial (sitePC base 26) s) :
    let u := emit_doneCall s base l.scratch.base (source initial)
    Handoff p l code s u (childPC base .emit_done) (sitePC base 30) ∧
      DoneArgs l initial u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_,?_⟩⟩
  · unfold emit_doneCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold emit_doneCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 3 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold emit_doneCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold emit_doneCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

structure ZeroArgs (l : Layout) (k : Fin 4) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some (lookupArea l k).base
  second : s.regs.get? .x11 = some 1848

theorem zero_handoff (_o : Start p base l i book d code initial) (h : Selected p base l code initial k (sitePC base 31) s) :
    let u := zeroCall s base (lookupArea l k).base
    Handoff p l code s u (childPC base .zero) (sitePC base 34) ∧
      ZeroArgs l k u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_⟩⟩
  · unfold zeroCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold zeroCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold zeroCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold zeroCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

structure CopyArgs (l : Layout) (k : Fin 4) (initial : Machine) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some (lookupArea l k).base
  second : s.regs.get? .x11 = some (source initial)
  third : s.regs.get? .x12 = some 32

theorem copy_handoff (_o : Start p base l i book d code initial) (h : Selected p base l code initial k (sitePC base 34) s) :
    let u := copyCall s base (lookupArea l k).base (source initial)
    Handoff p l code s u (childPC base .copy) (sitePC base 38) ∧
      CopyArgs l k initial u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_,?_⟩⟩
  · unfold copyCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold copyCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 3 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold copyCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

structure InsertArgs (l : Layout) (k : Fin 4) (n : Nat) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (lookupArea l k).base
  third : s.regs.get? .x12 = some (memberArea l n).base

theorem insert_handoff (_o : Start p base l i book d code initial) (h : Scan p base l code initial k n (sitePC base 48) s) :
    let u := candidate_insertCall s base l.scratch.base (lookupArea l k).base (memberArea l n).base
    Handoff p l code s u (childPC base .candidate_insert) (sitePC base 52) ∧
      InsertArgs l k n u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_,?_⟩⟩
  · unfold candidate_insertCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold candidate_insertCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 3 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold candidate_insertCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold candidate_insertCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

structure LaunchArgs (l : Layout) (k : Fin 4) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (lookupArea l k).base

theorem launch_handoff (_o : Start p base l i book d code initial) (h : Selected p base l code initial k (sitePC base 55) s) :
    let u := lookup_advanceCall s base l.scratch.base (lookupArea l k).base
    Handoff p l code s u (childPC base .lookup_advance) (sitePC base 58) ∧
      LaunchArgs l k u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_⟩⟩
  · unfold lookup_advanceCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold lookup_advanceCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold lookup_advanceCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

end Discv5.LookupStart.RISCV64
