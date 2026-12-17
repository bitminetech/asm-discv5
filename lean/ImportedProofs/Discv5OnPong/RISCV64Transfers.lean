import ImportedProofs.Discv5OnPong.RISCV64ArgsC
import ImportedProofs.Discv5OnPong.RISCV64ArgsB
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

theorem copyIP_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .copyIP s) (guard : Guard p base initial s)
    (host : CopyMapping p (childPC base .copy) (copyCall s base (BitVec.ofNat 64 (octets i))) code) :
    Total (Step c) (Audit c) .copyIP s (Inv p base l i d code initial .copyId) := by
  have call : Handoff p base l code initial s (copyCall s base (BitVec.ofNat 64 (octets i))) (childPC base .copy) (sitePC base 78) :=
    copyIP_handoff w.1
  have arg : CopyArgs (baseAt l d 32) (addr l (ramView p s) (ipRoot l i.query)) (seen i).bytes.length (copyCall s base (BitVec.ofNat 64 (octets i))) := copyIP_args w
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty,dst,src⟩ := w
  have path := (copy_call guard h.pc size (o.aligned _)).1
  have stable := addressed.changed.scratch o.before.valid
  have located := loc.keep o.before.valid o.before.decoded stable
  have offset : OnPong.start (ramView p s) (ipRoot l i.query) = OnPong.start (ramView p initial) (ipRoot l i.query) := by
    have same := stable.inside (o.before.decoded.field_in (r := 2) o.before.valid loc.live)
    unfold OnPong.start ipRoot
    rw [same.word 8 (by simp)]
  have mv := addressed.move located
  have entry := arg.enter mv o call host
  obtain ⟨t,ys,run,_⟩ := (links.copy.termination _ _ _ entry).1
  refine ⟨⟨_,t,.copyIP path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | copyIP alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := copy_return entry child
    obtain ⟨pins,edit,out⟩ := copy_post o call arg mv entry child
    obtain ⟨rseq,rrequest,rslot⟩ := copyIP_regs ret
    exact ⟨.copyIP call arg offset entry child,pins,selected,rseq.trans seq,rrequest.trans req,
      loc,len,rslot.trans slotReg,addressed.copied o.before.valid located empty edit out⟩

theorem copyId_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .copyId s) (guard : Guard p base initial s)
    (host : CopyMapping p (childPC base .copy) (copy_9Call s base (slot l d).base l.scratch.base) code) :
    Total (Step c) (Audit c) .copyId s (Inv p base l i d code initial .retire) := by
  have call : Handoff p base l code initial s (copy_9Call s base (slot l d).base l.scratch.base) (childPC base .copy) (sitePC base 82) :=
    copyId_handoff w.1
  have arg : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 (copy_9Call s base (slot l d).base l.scratch.base) := copyId_args
  obtain ⟨h,selected,seq,req,loc,len,slotReg,filled⟩ := w
  have path := (copy_9_call guard h.pc slotReg h.work (o.aligned _)).1
  have mv := filled.move o.before.valid
  have entry := arg.enter mv o call host
  obtain ⟨t,ys,run,_⟩ := (links.copy.termination _ _ _ entry).1
  refine ⟨⟨_,t,.copyId path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | copyId alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := copy_return entry child
    obtain ⟨pins,edit,out⟩ := copy_post o call arg mv entry child
    obtain ⟨rseq,rrequest⟩ := copyId_regs ret
    exact ⟨.copyId call arg entry child,pins,selected,rseq.trans seq,rrequest.trans req,
      filled.copied o.before loc.valid (by have := loc.size; omega) edit out⟩

end Discv5.OnPong.RISCV64
