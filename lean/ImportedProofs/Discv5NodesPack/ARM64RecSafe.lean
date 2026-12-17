import ImportedProofs.Discv5NodesPack.ARM64Check

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {rec : Record} {u v : State}

namespace RecordArgs
variable (h : RecordArgs l rec s) {q : Address}
include h

theorem context_inside (g : l.Valid i)
    (hit : (Discv5.Requirements.ResultRecord.ARM64.contextExtent s).Contains q) : NodesSend.privateByte l q := by
  apply NodesSend.private_scratch
  rw [Discv5.Requirements.ResultRecord.ARM64.contextExtent,h.work] at hit
  have room := g.room
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.scratch.base.toNat + 16 := hit.2
  omega

theorem state_inside (hit : (Discv5.Requirements.ResultRecord.ARM64.stateExtent s).Contains q) : NodesSend.privateByte l q := by
  apply NodesSend.ARM64.private_state
  rw [Discv5.Requirements.ResultRecord.ARM64.stateExtent,h.state] at hit
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.state.toNat + 492 := hit.2
  change q.toNat < l.state.toNat + 245392
  omega

theorem slot_inside (nz : Discv5.Model.ResultRecord.ARM64.selected s ≠ 0#64)
    (hit : (Discv5.Requirements.ResultRecord.ARM64.slotExtent s).Contains q) : NodesSend.privateByte l q := by
  rw [Discv5.Requirements.ResultRecord.ARM64.slotExtent,h.selector] at hit
  rw [h.selector] at nz
  exact NodesSend.ARM64.private_state ((h.lease.slot nz).2 _ hit)

end RecordArgs

theorem safe_record (o : Start l I R flag code initial) (args : RecordArgs l rec u)
    (en : Discv5.Requirements.ResultRecord.ARM64.Entry u) (text : ∀ q, (Discv5.Requirements.ResultRecord.ARM64.codeExtent u).Contains q → code q)
    {ys} (body : Discv5.Requirements.ResultRecord.ARM64.Completed u v ys) :
    NodesSend.ARM64.RecordSafe l code u ys := by
  obtain ⟨reads,fetch,_⟩ := (links.record.memorySafety u en).2 _ _ body
  constructor
  · intro read hit
    have ok := reads read hit
    refine ⟨ok,?_⟩
    intro j hj
    have loc := ok.2.2 j (ok.1 ▸ hj)
    split at loc
    · exact loc.elim (args.context_inside o.data.valid) args.state_inside
    · exact args.slot_inside (by assumption) loc
  · intro ev hit
    exact ⟨(fetch ev hit).1,fun j hj => text _ ((fetch ev hit).2 j hj)⟩

end Discv5.NodesPack.ARM64
