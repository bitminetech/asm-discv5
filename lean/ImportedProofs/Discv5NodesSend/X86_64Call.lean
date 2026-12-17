import ImportedProofs.Discv5NodesSend.X86_64Guard

namespace Discv5.NodesSend.X86_64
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

variable {k : Nat} {a : Id} {rec : Record}

structure Called (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Cpu) (k : Nat) (a : Id) (j : Site) (s : Cpu) : Prop extends Held l r code initial k a s where
  back : s.mem.readSize .q s.regs.rsp = sitePC initial.rip j

theorem Held.lease (o : Start l i r code initial) (h : Held l r code initial k a s)
    (member : rec ∈ r.records) : Lease l (byteView s.mem) rec :=
  ⟨(o.source.keep o.space o.save h.frame).records rec member,
    (OnTalkReq.before o.space.inner.valid o.input (stable o.space o.save h.frame)).state,
    o.space.valid.canonical rec member⟩

theorem Here.record (o : Start l i r code initial) (h : Here l r code initial k a 23 s)
    (member : rec ∈ r.records) (room : a.length ≤ (response r).payload.length)
    (selector : s.mem.readSize .q (cell l.scratch.base (index r k)) = rec.selector)
    (m : RecordMapping auth (recordCall initial.rip (picked initial.rip rec.selector s))) :
    Replay initial.rip (continuation initial) s (readTrace initial.rip l.scratch.base (index r k) ++ (recordEvents initial.rip (stack initial).base)) (recordCall initial.rip (picked initial.rip rec.selector s)) ∧
    Called l r code initial k a 26 (recordCall initial.rip (picked initial.rip rec.selector s)) ∧
    RecordArgs l rec (recordCall initial.rip (picked initial.rip rec.selector s)) ∧
    Discv5.Requirements.ResultRecord.X86_64.Entry (recordAuthority auth) (recordCall initial.rip (picked initial.rip rec.selector s)) := by
  obtain ⟨load,c⟩ := read_run o.entry (h.cursor o) h.work h.idx selector
  have path := record_call o.entry c (o.child .record)
  have top : (picked initial.rip rec.selector s).regs.rsp = (stack initial).base := h.sp
  rw [top] at path
  have same : CallFrame l code (byteView s.mem) (byteView (recordCall initial.rip (picked initial.rip rec.selector s)).mem) := by
    apply call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 26)
    rw [h.sp]; exact o.sp
  have frame := h.frame.trans same.partial
  have stored := same.stored o.space room h.stored
  have called : Called l r code initial k a 26 (recordCall initial.rip (picked initial.rip rec.selector s)) :=
    ⟨⟨h.work,h.idx,h.limit,h.ptr,h.fixed,frame,stored⟩,Bucket.X86_64.read_write_word _ _ _⟩
  have args : RecordArgs l rec (recordCall initial.rip (picked initial.rip rec.selector s)) :=
    ⟨⟨o.arch,(congrArg (fun z => z-8#64) h.sp).trans o.sp,h.live,h.df⟩,h.work,rfl,
      called.toHeld.lease o member⟩
  exact ⟨load.append path,called,args,args.enter o.space m⟩

theorem Here.copy (o : Start l i r code initial) (h : Here l r code initial k a 26 s)
    (member : rec ∈ r.records) (room : a.length ≤ (response r).payload.length)
    (recordPtr : s.regs.rax = rec.ptr l)
    (length : s.regs.rdx = rec.size)
    (space : a.length + rec.bytes.length ≤ (response r).payload.length)
    (m : CopyMapping auth (copyCall initial.rip s) code) :
    Replay initial.rip (continuation initial) s (copyEvents initial.rip (stack initial).base) (copyCall initial.rip s) ∧
    Called l r code initial k a 29 (copyCall initial.rip s) ∧
    CopyArgs l a rec (copyCall initial.rip s) ∧
    Copy.X86_64.Entry (copyAuthority auth) (copyCall initial.rip s) := by
  have path := copy_call o.entry (h.cursor o) (o.child .copy)
  have top : s.regs.rsp = (stack initial).base := h.sp
  rw [top] at path
  have same : CallFrame l code (byteView s.mem) (byteView (copyCall initial.rip s).mem) := by
    apply call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 29)
    rw [h.sp]; exact o.sp
  have frame := h.frame.trans same.partial
  have stored := same.stored o.space room h.stored
  have called : Called l r code initial k a 29 (copyCall initial.rip s) :=
    ⟨⟨h.work,h.idx,h.limit,h.ptr,h.fixed,frame,stored⟩,Bucket.X86_64.read_write_word _ _ _⟩
  have args : CopyArgs l a rec (copyCall initial.rip s) :=
    ⟨⟨o.arch,(congrArg (fun z => z-8#64) h.sp).trans o.sp,h.live,h.df⟩,h.ptr,recordPtr,length,
      called.toHeld.lease o member⟩
  exact ⟨path,called,args,args.enter o.space (slice o.space space) m⟩

end Discv5.NodesSend.X86_64
