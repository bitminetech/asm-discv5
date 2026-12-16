import ImportedProofs.Discv5OnPing.RISCV64Way

noncomputable section

namespace Discv5.OnPing.RISCV64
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

open PacketEncode.RISCV64 (fixedRegs)

variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}
variable (h : Interface base r d c initial)
include h

theorem Interface.idStep (here : Accepted p base initial s) :
    BodyReplay base (link initial) s (identifierEvents base) (identifierCall s base l.scratch.base) ∧
    (identifierEvents base).length = 3 ∧
    ReqidOut.RISCV64.Entry p (identifierCall s base l.scratch.base) (childPC base .identifier) ∧
    Args p l r (identifierCall s base l.scratch.base) ∧
    (∀ t xs, ReqidOut.RISCV64.Completed (childPC base .identifier) (identifierCall s base l.scratch.base) t xs →
      Writing p base l r code initial 24 r.idBytes t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨e,t,probe,valid⟩ := copy
  obtain ⟨z,path⟩ := h.front.decompose probe
  have back := path.continue_call h.front valid
  obtain ⟨body,args,entry,frame⟩ := prepare_id o back (path.frame h.front)
    (h.idMap _ here) (h.idRead0 _ here)
  exact ⟨body,rfl,entry,args,fun _ _ run => o.id_done back args entry frame run⟩

theorem Interface.seqStep (here : Identified p base l initial s) :
    BodyReplay base (link initial) s (sequenceEvents base l.scratch.base l.state) (sequenceCall base l.state r.sequence s) ∧
    (sequenceEvents base l.scratch.base l.state).length = 3 ∧
    RLPUInt.RISCV64.Entry (scalarLayout p) (sequenceCall base l.state r.sequence s) (childPC base .scalar) ∧
    ScalarArgs l r.idBytes r.sequence (sequenceCall base l.state r.sequence s) ∧
    (∀ t xs, RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) (sequenceCall base l.state r.sequence s) t xs →
      Writing p base l r code initial 27 (mid r) t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.idStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.sequence o
    (h.seqMap _ here) (h.seqRead0 _ here) (h.seqRead1 _ here) (h.seqRead2 _ here)
  exact ⟨path,rfl,entry,args,fun _ _ run =>
    ready.scalar o args (space_seq r) entry run⟩

theorem Interface.ipStep (here : Sequenced p base l r initial s) :
    BodyReplay base (link initial) s (bytesEvents base (sender l) r.family) (bytesCall base (sender l) r.family s) ∧
    (bytesEvents base (sender l) r.family).length = ipSteps p s ∧
    RLPBytes.RISCV64.Entry (ReqidOut.RISCV64.layout p) (bytesCall base (sender l) r.family s) (childPC base .bytes) ∧
    BytesArgs p l r (bytesCall base (sender l) r.family s) ∧
    (∀ t xs, RLPBytes.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .bytes) (bytesCall base (sender l) r.family s) t xs →
      Writing p base l r code initial 34 (tail r) t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.seqStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.bytes o
    (h.ipMap _ here) (h.ipRead0 _ here) (h.ipRead1 _ here)
  refine ⟨path,?_,entry,args,fun _ _ run =>
    ready.bytes o args (space_ip r) entry run⟩
  rw [ipSteps,w.endpoint,Option.getD_some,← view_word,(w.source o).family,bytesEvents]
  split <;> rfl

theorem Interface.portStep (here : Addressed p base l r initial s) :
    BodyReplay base (link initial) s (portEvents base (sender l)) (portCall base r.portWord s) ∧
    (portEvents base (sender l)).length = 2 ∧
    RLPUInt.RISCV64.Entry (scalarLayout p) (portCall base r.portWord s) (childPC base .scalar) ∧
    ScalarArgs l (tail r) r.portWord (portCall base r.portWord s) ∧
    (∀ t xs, RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) (portCall base r.portWord s) t xs →
      Writing p base l r code initial 36 (response r).payload t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.ipStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.port o
    (h.portMap _ here) (h.portRead0 _ here) (h.portRead1 _ here)
  exact ⟨path,rfl,entry,args,fun _ _ run =>
    ready.scalar o args (space_port r) entry run⟩

theorem Interface.replyStep (here : Ported p base l r initial s) :
    BodyReplay base (link initial) s (replyEvents base) (replyCall s base (atField l (response r).payload.length) l.scratch.base) ∧
    (replyEvents base).length = 4 ∧
    Reply.RISCV64.Entry (childPC base .reply) (response r) c (replyCall s base (atField l (response r).payload.length) l.scratch.base) ∧
    fixedRegs (replyCall s base (atField l (response r).payload.length) l.scratch.base) = fixedRegs initial ∧
    Parameters l r (childPC base .reply) (sitePC base 40) (replyCall s base (atField l (response r).payload.length) l.scratch.base) ∧
    KeptBytes l i r code (ramView p initial) (ramView p (pushState p initial base 13)) (ramView p (replyCall s base (atField l (response r).payload.length) l.scratch.base)) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.portStep prior).2.2.2.2 _ _ call
  obtain ⟨path,par,fixed,kept⟩ := w.reply o (h.replyRead0 _ here)
  have entry := establish o.space o.arch par kept.input kept.fields (h.replyMap _ here)
  exact ⟨path,rfl,entry,fixed,par,kept⟩

end Discv5.OnPing.RISCV64
