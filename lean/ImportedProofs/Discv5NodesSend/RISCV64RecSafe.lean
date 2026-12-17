import ImportedProofs.Discv5NodesSend.RISCV64Safe

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {u w v : Machine} {k : Nat} {rec : Record} {d : Round}

theorem private_state {q : Address} (hit : l.stateArea.Contains q) : privateByte l q :=
  .inr (.inr (.inr (.inl hit)))

namespace RecordArgs
variable (h : RecordArgs p l rec s) {q : Address}
include h

theorem context_inside (g : Space l i r code)
    (hit : (Discv5.Requirements.ResultRecord.RISCV64.contextExtent s).Contains q) : privateByte l q := by
  apply private_scratch
  rw [Discv5.Requirements.ResultRecord.RISCV64.contextExtent,h.work] at hit
  have room := g.inner.valid.room
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.scratch.base.toNat + (if Discv5.Model.ResultRecord.RISCV64.selected s = 0#64 then 16 else 0) := hit.2
  split at bound <;> omega

theorem state_inside (hit : (Discv5.Requirements.ResultRecord.RISCV64.stateExtent (view p s) s).Contains q) : privateByte l q := by
  apply private_state
  rw [Discv5.Requirements.ResultRecord.RISCV64.stateExtent,h.state] at hit
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.state.toNat + 492 := hit.2
  change q.toNat < l.state.toNat + 245392
  omega

theorem slot_inside (nz : Discv5.Model.ResultRecord.RISCV64.selected s ≠ 0#64)
    (hit : (Discv5.Requirements.ResultRecord.RISCV64.slotExtent s).Contains q) : privateByte l q := by
  rw [Discv5.Requirements.ResultRecord.RISCV64.slotExtent,h.selector] at hit
  rw [h.selector] at nz
  exact private_state ((h.lease.slot nz).2 _ hit)

end RecordArgs

def RecordSafe (p : Placement) (l : Layout) (code : Address → Prop) (s : Machine)
    (xs : List Discv5.Model.ResultRecord.RISCV64.Observation) : Prop :=
  (∀ read ∈ xs.filterMap Discv5.Model.ResultRecord.RISCV64.Observation.data, Discv5.Requirements.ResultRecord.RISCV64.ReadAllowed (view p s) s read ∧
    ∀ j < read.2, privateByte l (read.1 + BitVec.ofNat 64 j)) ∧
  ∀ ev ∈ xs, ∀ g ∈ ev.fetches, ∀ j < g.2, code (g.1 + BitVec.ofNat 64 j) ∧
      p.executable (g.1 + BitVec.ofNat 64 j)

theorem safe_record (h : Entry base r c initial) (path : CopiedAt p base l r initial k rec d s u w)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    RecordSafe p l code (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) d.record := by
  have text := h.recordText _ _ _ path.selected fit item
  have args := path.recordArgs
  have o := h.env.origin
  obtain ⟨reads,fetch,_⟩ := (links.record.memorySafety (view p (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)) (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) path.recordEntry).2 _ _ path.recordRun
  constructor
  · intro read hit
    have ok := reads read hit
    refine ⟨ok,?_⟩
    intro j hj
    rcases ok.2.1 with ctx|record
    · exact args.context_inside o.space (ctx j hj)
    · rw [Discv5.Requirements.ResultRecord.RISCV64.recordExtent] at record
      split at record
      · exact args.state_inside (record j hj)
      · exact args.slot_inside (by assumption) (record j hj)
  · intro ev hit g used j hj
    have ok := fetch ev hit g used
    exact ⟨text _ (ok.1 j hj),ok.2 j hj⟩

end Discv5.NodesSend.RISCV64
