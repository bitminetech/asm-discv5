import ImportedProofs.Discv5OnPing.X86_64Way

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}
variable (h : Interface auth r d c initial)
include h

theorem Interface.idStep (here : Accepted initial s) :
    Replay initial.rip (continuation initial) s (identifierEvents initial.rip (stack initial).base) (identifierCall initial.rip s) ∧
    (identifierEvents initial.rip (stack initial).base).length = 3 ∧
    ReqidOut.X86_64.Entry (access auth) (identifierCall initial.rip s) ∧
    Args l r (identifierCall initial.rip s) ∧
    (∀ t xs, ReqidOut.X86_64.Completed (identifierCall initial.rip s) t xs →
      Writing l r code initial 18 r.idBytes t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨e,t,probe,valid⟩ := copy
  obtain ⟨z,path⟩ := h.front.decompose probe
  have back := path.continue_call h.front valid
  obtain ⟨body,args,entry,frame⟩ := prepare_id o back (path.frame h.front)
    (h.idMap _ here)
  exact ⟨body,rfl,entry,args,fun _ _ run => o.id_done back args entry frame run⟩

theorem Interface.seqStep (here : Identified initial s) :
    Replay initial.rip (continuation initial) s (sequenceEvents initial.rip l.scratch.base l.state (stack initial).base) (sequenceCall initial.rip l.state r.sequence s) ∧
    (sequenceEvents initial.rip l.scratch.base l.state (stack initial).base).length = 4 ∧
    RLPUInt.X86_64.Entry (scalarAuthority auth) (sequenceCall initial.rip l.state r.sequence s) ∧
    ScalarArgs l r.idBytes r.sequence (sequenceCall initial.rip l.state r.sequence s) ∧
    (∀ t xs, RLPUInt.X86_64.Completed (sequenceCall initial.rip l.state r.sequence s) t xs →
      Writing l r code initial 22 (mid r) t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.idStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.sequence o
    (h.seqMap _ here)
  exact ⟨path,rfl,entry,args,fun _ _ run =>
    ready.scalar o args (space_seq r) entry run⟩

theorem Interface.ipStep (here : Sequenced l r initial s) :
    Replay initial.rip (continuation initial) s (bytesEvents initial.rip (sender l) (stack initial).base) (bytesCall initial.rip r.family s) ∧
    (bytesEvents initial.rip (sender l) (stack initial).base).length = 7 ∧
    RLPBytes.X86_64.Entry (bytesAuthority auth) (bytesCall initial.rip r.family s) ∧
    BytesArgs l r (bytesCall initial.rip r.family s) ∧
    (∀ t xs, RLPBytes.X86_64.Completed (bytesCall initial.rip r.family s) t xs →
      Writing l r code initial 29 (tail r) t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.seqStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.bytes o
    (h.ipMap _ here)
  exact ⟨path,rfl,entry,args,fun _ _ run =>
    ready.bytes o args (space_ip r) entry run⟩

theorem Interface.portStep (here : Addressed l r initial s) :
    Replay initial.rip (continuation initial) s (portEvents initial.rip (sender l) (stack initial).base) (portCall initial.rip r.portWord s) ∧
    (portEvents initial.rip (sender l) (stack initial).base).length = 3 ∧
    RLPUInt.X86_64.Entry (scalarAuthority auth) (portCall initial.rip r.portWord s) ∧
    ScalarArgs l (tail r) r.portWord (portCall initial.rip r.portWord s) ∧
    (∀ t xs, RLPUInt.X86_64.Completed (portCall initial.rip r.portWord s) t xs →
      Writing l r code initial 32 (response r).payload t) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.ipStep prior).2.2.2.2 _ _ call
  obtain ⟨path,ready,args,entry⟩ := w.port o
    (h.portMap _ here)
  exact ⟨path,rfl,entry,args,fun _ _ run =>
    ready.scalar o args (space_port r) entry run⟩

theorem Interface.replyStep (here : Ported l r initial s) :
    Replay initial.rip (continuation initial) s (replyEvents initial.rip (stack initial).base) (replyCall initial.rip s) ∧
    (replyEvents initial.rip (stack initial).base).length = 4 ∧
    Reply.X86_64.Entry auth (response r) c (replyCall initial.rip s) ∧
    fixedRegs (replyCall initial.rip s) = fixedRegs initial ∧
    Parameters l r (childPC initial.rip .reply) (sitePC initial.rip 36) (replyCall initial.rip s) ∧
    KeptBytes l i r code (byteView initial.mem) (byteView (frameState initial).mem) (byteView (replyCall initial.rip s).mem) := by
  have o := h.front.origin
  have copy := here
  obtain ⟨z,xs,prior,call⟩ := copy
  have w := (h.portStep prior).2.2.2.2 _ _ call
  obtain ⟨path,par,fixed,kept⟩ := w.reply o
  have entry := establish o.space o.arch par kept.input kept.fields (h.replyMap _ here)
  exact ⟨path,rfl,entry,fixed,par,kept⟩

end Discv5.OnPing.X86_64
