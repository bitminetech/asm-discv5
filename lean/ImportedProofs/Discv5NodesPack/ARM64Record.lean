import ImportedProofs.Discv5NodesPack.ARM64Stream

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

open NodesSend (Lease)
open NodesSend.ARM64 (RecordMapping)

structure AtChild (l : Layout) (s : State) : Prop where
  arch : l.isa = .arm64
  sp : s.sp = level l
  live : s.status = .Running

theorem AtChild.align (h : AtChild l s) (g : Space l code) (v : l.Valid i) : s.sp.toNat % 16 = 0 := by
  have width : (Reply.upper l).bytes = 96 := by rw [Reply.upper,h.arch]
  have pre := v.stackAlign
  have link : l.linkBytes = 0 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,show (NodesSend.outer l).bytes = (Reply.upper l).bytes from rfl,width]
  omega

variable {rec : Record}

structure RecordArgs (l : Layout) (rec : Record) (s : State) : Prop extends AtChild l s where
  work : Discv5.Model.ResultRecord.ARM64.scratch s = l.scratch.base
  selector : Discv5.Model.ResultRecord.ARM64.selected s = rec.selector
  lease : Lease l s.mem rec

namespace RecordArgs
variable (h : RecordArgs l rec s)
include h

theorem state : Discv5.Model.ResultRecord.ARM64.stateBase s = l.state := by
  rw [Discv5.Model.ResultRecord.ARM64.stateBase,h.work]
  exact h.lease.state

theorem pair : Discv5.Model.ResultRecord.ARM64.outcome s = (rec.ptr l,rec.size) := by
  rw [Discv5.Model.ResultRecord.ARM64.outcome,h.work,h.selector]
  exact h.lease.pair

theorem enter (g : Space l code) (v : l.Valid i) (m : RecordMapping s) :
    Discv5.Requirements.ResultRecord.ARM64.Entry s := by
  refine ⟨m.loaded,m.codeValid,h.live,h.align g v,m.returnAligned,m.returnExecutable,m.returnOutside,
    ?_,?_,m.localRead,m.slotRead,?_,?_,m.localBytes,m.slotBytes⟩
  · intro _
    rw [Discv5.Requirements.ResultRecord.ARM64.contextExtent,Discv5.Requirements.ResultRecord.ARM64.stateExtent,h.work,h.state]
    exact Lease.localValid v
  · intro nz
    rw [Discv5.Requirements.ResultRecord.ARM64.slotExtent,h.selector]
    exact (h.lease.slot (h.selector ▸ nz)).1
  · intro z
    rw [h.state]
    exact h.lease.localLength (h.selector ▸ z)
  · intro nz
    rw [h.selector]
    exact h.lease.slotLength (h.selector ▸ nz)

theorem returned {xs} (entry : Discv5.Requirements.ResultRecord.ARM64.Entry s)
    (run : Discv5.Requirements.ResultRecord.ARM64.Completed s t xs) :
    t.readReg64 .x0 = rec.ptr l ∧ t.readReg64 .x1 = rec.size := by
  have eq := links.record.reference s t xs entry run
  rw [h.pair] at eq
  exact Prod.mk.inj eq

end RecordArgs
end Discv5.NodesPack.ARM64
