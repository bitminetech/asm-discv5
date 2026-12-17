import ImportedProofs.Discv5LookupAdvance.RISCV64Pass
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure DistanceInput (l : Layout) (i : Input) (j : Fin 16) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some (lookupArea l i.lookup).base
  second : s.regs.get? .x11 = some (candidateArea l i.lookup j).base

theorem dist_handoff (_o : Start p base l i peers d code initial) (h : Focus p base l i code initial j progress (sitePC base 51) s) :
    let u := lookup_distancesCall s base (lookupArea l i.lookup).base (candidateArea l i.lookup j).base
    Handoff p l code s u (childPC base .lookup_distances) (sitePC base 54) ∧
      DistanceInput l i j u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ _ => rfl⟩,
    ⟨?_,?_⟩⟩
  · unfold lookup_distancesCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold lookup_distancesCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold lookup_distancesCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold lookup_distancesCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

structure StartInput (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (candidateArea l i.lookup j).base
  third : s.regs.get? .x12 = some (parameters l i j cand).kind
  fourth : s.regs.get? .x13 = some (parameters l i j cand).count
  fifth : s.regs.get? .x14 = some (parameters l i j cand).distances

theorem request_handoff (_o : Start p base l i peers d code initial) (h : Focus p base l i code initial j progress (sitePC base 58) s)
    (packed : RequestRegs l i j cand s) :
    let u := request_startCall s base l.scratch.base (candidateArea l i.lookup j).base
    Handoff p l code s u (childPC base .request_start) (sitePC base 61) ∧
      StartInput l i j cand u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ _ => rfl⟩,
    ⟨?_,?_,?_,?_,?_⟩⟩
  · unfold request_startCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold request_startCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold request_startCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact packed.1
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact packed.2.1
  ·
    unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact packed.2.2

structure DoneInput (l : Layout) (i : Input) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (lookupArea l i.lookup).base
  third : s.regs.get? .x12 = some i.found

theorem emit_handoff (_o : Start p base l i peers d code initial) (h : Pinned p base l i code initial (sitePC base 72) s) :
    let u := emit_doneCall s base l.scratch.base (lookupArea l i.lookup).base i.found
    Handoff p l code s u (childPC base .emit_done) (sitePC base 76) ∧
      DoneInput l i u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ _ => rfl⟩,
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

end Discv5.LookupAdvance.RISCV64
