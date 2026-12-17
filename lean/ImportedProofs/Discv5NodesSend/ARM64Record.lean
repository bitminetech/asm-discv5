import ImportedProofs.Discv5NodesSend.Lease
import ImportedProofs.Discv5NodesSend.ARM64Writer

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

variable {rec : Record}

structure RecordMapping (s : State) : Prop where
  loaded : Discv5.Model.ResultRecord.ARM64.ImageLoaded s.pc s.mem
  codeValid : (Discv5.Requirements.ResultRecord.ARM64.codeExtent s).Valid
  returnAligned : (Discv5.Model.ResultRecord.ARM64.link s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (Discv5.Model.ResultRecord.ARM64.link s) 4 = true
  returnOutside : ∀ i : Fin 8, Discv5.Model.ResultRecord.ARM64.link s ≠ Discv5.Model.ResultRecord.ARM64.sitePC s.pc i
  localRead : Discv5.Model.ResultRecord.ARM64.selected s = 0#64 →
    s.mem.canRead (Discv5.Model.ResultRecord.ARM64.scratch s + 8#64) 8 = true ∧ s.mem.canRead (Discv5.Model.ResultRecord.ARM64.stateBase s + 184#64) 8 = true
  slotRead : Discv5.Model.ResultRecord.ARM64.selected s ≠ 0#64 → s.mem.canRead (Discv5.Model.ResultRecord.ARM64.selected s + 136#64) 8 = true
  localBytes : Discv5.Model.ResultRecord.ARM64.selected s = 0#64 → ∀ i < 300,
    s.mem.canRead (Discv5.Model.ResultRecord.ARM64.stateBase s + 192#64 + BitVec.ofNat 64 i) 1 = true
  slotBytes : Discv5.Model.ResultRecord.ARM64.selected s ≠ 0#64 → ∀ i < 300,
    s.mem.canRead (Discv5.Model.ResultRecord.ARM64.selected s + 144#64 + BitVec.ofNat 64 i) 1 = true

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

theorem enter (g : Space l i r code) (m : RecordMapping s) :
    Discv5.Requirements.ResultRecord.ARM64.Entry s := by
  refine ⟨m.loaded,m.codeValid,h.live,h.align g,m.returnAligned,m.returnExecutable,m.returnOutside,
    ?_,?_,m.localRead,m.slotRead,?_,?_,m.localBytes,m.slotBytes⟩
  · intro _
    rw [Discv5.Requirements.ResultRecord.ARM64.contextExtent,Discv5.Requirements.ResultRecord.ARM64.stateExtent,h.work,h.state]
    exact Lease.localValid g.inner.valid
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
end Discv5.NodesSend.ARM64
