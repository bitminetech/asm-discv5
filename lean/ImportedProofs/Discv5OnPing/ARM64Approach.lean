import ImportedProofs.Discv5OnPing.ARM64Way

namespace Discv5.OnPing.ARM64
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

open PacketEncode.ARM64 (fixedRegs)

variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))}
variable (h : Interface r d c initial)
include h

theorem Interface.idStep (here : Accepted initial s) :
    Replay initial.pc (continuation initial) s (identifierEvents initial.pc) (identifierCall initial.pc s) ∧
    (identifierEvents initial.pc).length = 3 ∧
    ReqidOut.ARM64.Entry (identifierCall initial.pc s) ∧
    Args l r (identifierCall initial.pc s) ∧
    (∀ t xs, ReqidOut.ARM64.Completed (identifierCall initial.pc s) t xs →
      Writing l r code initial 17 r.idBytes t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨e,t,probe,valid⟩ := copy
  obtain ⟨z,path⟩ := h.front.decompose probe
  have back := path.continue_call h.front valid
  obtain ⟨body,args,entry,frame⟩ := prepare_id o back (path.frame h.front)
    (h.idMap _ here) (h.idRead0 _ here)
  exact ⟨body,rfl,entry,args,fun _ _ run => o.id_done back args entry frame run⟩

theorem Interface.seqStep (here : Identified initial s) :
    Replay initial.pc (continuation initial) s (sequenceEvents initial.pc l.scratch.base l.state) (sequenceCall initial.pc l.state r.sequence s) ∧
    (sequenceEvents initial.pc l.scratch.base l.state).length = 3 ∧
    RLPUInt.ARM64.Entry (sequenceCall initial.pc l.state r.sequence s) ∧
    ScalarArgs l r.idBytes r.sequence (sequenceCall initial.pc l.state r.sequence s) ∧
    (∀ t xs, RLPUInt.ARM64.Completed (sequenceCall initial.pc l.state r.sequence s) t xs →
      Writing l r code initial 20 (mid r) t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.idStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.sequence o
    (h.seqMap _ here) (h.seqRead0 _ here) (h.seqRead1 _ here) (h.seqRead2 _ here)
  exact ⟨path,rfl,entry,args,fun _ _ run =>
    ready.scalar o args (space_seq r) entry run⟩

theorem Interface.ipStep (here : Sequenced l r initial s) :
    Replay initial.pc (continuation initial) s (bytesEvents initial.pc (sender l)) (bytesCall initial.pc r.family s) ∧
    (bytesEvents initial.pc (sender l)).length = 7 ∧
    RLPBytes.ARM64.Entry (bytesCall initial.pc r.family s) ∧
    BytesArgs l r (bytesCall initial.pc r.family s) ∧
    (∀ t xs, RLPBytes.ARM64.Completed (bytesCall initial.pc r.family s) t xs →
      Writing l r code initial 27 (tail r) t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.seqStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.bytes o
    (h.ipMap _ here) (h.ipRead0 _ here) (h.ipRead1 _ here)
  exact ⟨path,rfl,entry,args,fun _ _ run =>
    ready.bytes o args (space_ip r) entry run⟩

theorem Interface.portStep (here : Addressed l r initial s) :
    Replay initial.pc (continuation initial) s (portEvents initial.pc (sender l)) (portCall initial.pc r.portWord s) ∧
    (portEvents initial.pc (sender l)).length = 2 ∧
    RLPUInt.ARM64.Entry (portCall initial.pc r.portWord s) ∧
    ScalarArgs l (tail r) r.portWord (portCall initial.pc r.portWord s) ∧
    (∀ t xs, RLPUInt.ARM64.Completed (portCall initial.pc r.portWord s) t xs →
      Writing l r code initial 29 (response r).payload t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.ipStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.port o
    (h.portMap _ here) (h.portRead0 _ here) (h.portRead1 _ here)
  exact ⟨path,rfl,entry,args,fun _ _ run =>
    ready.scalar o args (space_port r) entry run⟩

theorem Interface.replyStep (here : Ported l r initial s) :
    Replay initial.pc (continuation initial) s (replyEvents initial.pc) (replyCall initial.pc s) ∧
    (replyEvents initial.pc).length = 4 ∧
    Reply.ARM64.Entry (response r) c (replyCall initial.pc s) ∧
    fixedRegs (replyCall initial.pc s) = fixedRegs initial ∧
    Parameters l r (childPC initial.pc .reply) (sitePC initial.pc 33) (replyCall initial.pc s) ∧
    KeptBytes l i r code initial.mem (pushed initial 6).mem (replyCall initial.pc s).mem := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.portStep prior).2.2.2.2 _ _ call
  obtain ⟨path,par,fixed,kept⟩ := w.reply o (h.replyRead0 _ here)
  have entry := establish o.space o.arch par kept.input kept.fields (h.replyMap _ here)
  exact ⟨path,rfl,entry,fixed,par,kept⟩

end Discv5.OnPing.ARM64
