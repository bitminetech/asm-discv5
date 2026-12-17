import ImportedProofs.Discv5NodesSend.ARM64Safe

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {u w v : State} {k : Nat} {rec : Record} {d : Round}

theorem private_state {q : Address} (hit : l.stateArea.Contains q) : privateByte l q :=
  .inr (.inr (.inr (.inl hit)))

namespace RecordArgs
variable (h : RecordArgs l rec s) {q : Address}
include h

theorem context_inside (g : Space l i r code)
    (hit : (Discv5.Requirements.ResultRecord.ARM64.contextExtent s).Contains q) : privateByte l q := by
  apply private_scratch
  rw [Discv5.Requirements.ResultRecord.ARM64.contextExtent,h.work] at hit
  have room := g.inner.valid.room
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.scratch.base.toNat + 16 := hit.2
  omega

theorem state_inside (hit : (Discv5.Requirements.ResultRecord.ARM64.stateExtent s).Contains q) : privateByte l q := by
  apply private_state
  rw [Discv5.Requirements.ResultRecord.ARM64.stateExtent,h.state] at hit
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.state.toNat + 492 := hit.2
  change q.toNat < l.state.toNat + 245392
  omega

theorem slot_inside (nz : Discv5.Model.ResultRecord.ARM64.selected s ≠ 0#64)
    (hit : (Discv5.Requirements.ResultRecord.ARM64.slotExtent s).Contains q) : privateByte l q := by
  rw [Discv5.Requirements.ResultRecord.ARM64.slotExtent,h.selector] at hit
  rw [h.selector] at nz
  exact private_state ((h.lease.slot nz).2 _ hit)

end RecordArgs

def RecordSafe (l : Layout) (code : Address → Prop) (s : State)
    (xs : List Discv5.Model.ResultRecord.ARM64.Observation) : Prop :=
  (∀ read ∈ xs.filterMap Prod.snd, Discv5.Requirements.ResultRecord.ARM64.ReadAllowed s read ∧
    ∀ j < read.2, privateByte l (read.1 + BitVec.ofNat 64 j)) ∧
  ∀ ev ∈ xs, s.mem.canExec ev.1 4 = true ∧ ∀ i < 4, code (ev.1 + BitVec.ofNat 64 i)

theorem safe_record (h : Entry r c initial) (path : CopiedAt l r initial k rec d s u w)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    RecordSafe l code (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) d.record := by
  have text := h.recordText _ _ _ path.selected fit item
  have args := path.recordArgs
  have o := h.env.origin
  obtain ⟨reads,fetch,_⟩ := (links.record.memorySafety (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) path.recordEntry).2 _ _ path.recordRun
  constructor
  · intro read hit
    have ok := reads read hit
    refine ⟨ok,?_⟩
    intro j hj
    have loc := ok.2.2 j (ok.1 ▸ hj)
    split at loc
    · exact loc.elim (args.context_inside o.space) args.state_inside
    · exact args.slot_inside (by assumption) loc
  · intro ev hit
    exact ⟨(fetch ev hit).1,fun j hj => text _ ((fetch ev hit).2 j hj)⟩

end Discv5.NodesSend.ARM64
