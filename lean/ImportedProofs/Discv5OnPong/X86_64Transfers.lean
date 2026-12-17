import ImportedProofs.Discv5OnPong.X86_64ArgsC
import ImportedProofs.Discv5OnPong.X86_64ArgsB
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

theorem copyIP_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .copyIP s) (guard : Guard initial s)
    (host : CopyMapping (copyGrant auth) (copyCall initial.rip s) code) :
    Total (Step c) (Audit auth c) .copyIP s (Inv l i d code initial .copyId) := by
  have call : Handoff l code initial s (copyCall initial.rip s) (childPC initial.rip .copy) (sitePC initial.rip 72) :=
    copyIP_handoff o w.1
  have arg : CopyArgs (baseAt l d 32) (addr l (byteView s.mem) (ipRoot l i.query)) (seen i).bytes.length (copyCall initial.rip s) := copyIP_args w
  obtain ⟨h,selected,seq,req,loc,len,ptr,size,slotReg,addressed,empty,dst,src⟩ := w
  have path := copy_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have stable := addressed.changed.scratch o.before.valid
  have located := loc.keep o.before.valid o.before.decoded stable
  have offset : OnPong.start (byteView s.mem) (ipRoot l i.query) = OnPong.start (byteView initial.mem) (ipRoot l i.query) := by
    have same := stable.inside (o.before.decoded.field_in (r := 2) o.before.valid loc.live)
    unfold OnPong.start ipRoot
    rw [same.word 8 (by simp)]
  have mv := addressed.move located
  have entry := arg.enter mv o call host
  obtain ⟨t,ys,run,_⟩ := (links.copy.termination _ _ entry).1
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

theorem copyId_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .copyId s) (guard : Guard initial s)
    (host : CopyMapping (copyGrant auth) (copy_9Call initial.rip s) code) :
    Total (Step c) (Audit auth c) .copyId s (Inv l i d code initial .retire) := by
  have call : Handoff l code initial s (copy_9Call initial.rip s) (childPC initial.rip .copy) (sitePC initial.rip 76) :=
    copyId_handoff o w.1
  have arg : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 (copy_9Call initial.rip s) := copyId_args w
  obtain ⟨h,selected,seq,req,loc,len,slotReg,filled⟩ := w
  have path := copy_9_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have mv := filled.move o.before.valid
  have entry := arg.enter mv o call host
  obtain ⟨t,ys,run,_⟩ := (links.copy.termination _ _ entry).1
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

end Discv5.OnPong.X86_64
