import ImportedProofs.Discv5NodesPack.RISCV64Check

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}
variable {rec : Record} {u v : Machine}

namespace RecordArgs
variable (h : RecordArgs p l rec s) {q : Address}
include h

theorem context_inside (g : l.Valid i)
    (hit : (Discv5.Requirements.ResultRecord.RISCV64.contextExtent s).Contains q) : NodesSend.privateByte l q := by
  apply NodesSend.private_scratch
  rw [Discv5.Requirements.ResultRecord.RISCV64.contextExtent,h.work] at hit
  have room := g.room
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.scratch.base.toNat + (if Discv5.Model.ResultRecord.RISCV64.selected s = 0#64 then 16 else 0) := hit.2
  split at bound <;> omega

theorem state_inside (hit : (Discv5.Requirements.ResultRecord.RISCV64.stateExtent (view p s) s).Contains q) : NodesSend.privateByte l q := by
  apply NodesSend.RISCV64.private_state
  rw [Discv5.Requirements.ResultRecord.RISCV64.stateExtent,h.state] at hit
  refine ⟨hit.1,?_⟩
  have bound : q.toNat < l.state.toNat + 492 := hit.2
  change q.toNat < l.state.toNat + 245392
  omega

theorem slot_inside (nz : Discv5.Model.ResultRecord.RISCV64.selected s ≠ 0#64)
    (hit : (Discv5.Requirements.ResultRecord.RISCV64.slotExtent s).Contains q) : NodesSend.privateByte l q := by
  rw [Discv5.Requirements.ResultRecord.RISCV64.slotExtent,h.selector] at hit
  rw [h.selector] at nz
  exact NodesSend.RISCV64.private_state ((h.lease.slot nz).2 _ hit)

end RecordArgs

theorem safe_record (o : Start p base l I R flag code initial) (args : RecordArgs p l rec u)
    (en : Discv5.Requirements.ResultRecord.RISCV64.Entry (view p u) u) (text : ∀ q, (Discv5.Requirements.ResultRecord.RISCV64.codeExtent u).Contains q → code q)
    {ys} (body : Discv5.Requirements.ResultRecord.RISCV64.Completed u v ys) :
    NodesSend.RISCV64.RecordSafe p l code u ys := by
  obtain ⟨reads,fetch,_⟩ := (links.record.memorySafety (view p u) u en).2 _ _ body
  constructor
  · intro read hit
    have ok := reads read hit
    refine ⟨ok,?_⟩
    intro j hj
    rcases ok.2.1 with ctx|record
    · exact args.context_inside o.data.valid (ctx j hj)
    · rw [Discv5.Requirements.ResultRecord.RISCV64.recordExtent] at record
      split at record
      · exact args.state_inside (record j hj)
      · exact args.slot_inside (by assumption) (record j hj)
  · intro ev hit g used j hj
    have ok := fetch ev hit g used
    exact ⟨text _ (ok.1 j hj),ok.2 j hj⟩

end Discv5.NodesPack.RISCV64
