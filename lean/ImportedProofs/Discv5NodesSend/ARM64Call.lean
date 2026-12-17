import ImportedProofs.Discv5NodesSend.ARM64Guard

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

open PacketEncode.ARM64 (fixedRegs)

variable {k : Nat} {a : Id} {rec : Record}

structure Called (l : Layout) (r : Request) (code : Address → Prop)
    (initial : State) (k : Nat) (a : Id) (j : Site) (s : State) : Prop extends Held l r code initial k a s where
  back : s.readReg64 .lr = sitePC initial.pc j

theorem Held.lease (o : Start l i r code initial) (h : Held l r code initial k a s)
    (member : rec ∈ r.records) : Lease l s.mem rec :=
  ⟨(o.source.keep o.space o.save h.frame).records rec member,
    (OnTalkReq.before o.space.inner.valid o.input (stable o.space o.save h.frame)).state,
    o.space.valid.canonical rec member⟩

theorem Here.record (o : Start l i r code initial) (h : Here l r code initial k a 21 s)
    (member : rec ∈ r.records)
    (selector : s.mem.read64 (cell l.scratch.base (index r k)) = rec.selector)
    (platform : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
    (read : s.mem.canRead (cell l.scratch.base (index r k)) 8 = true)
    (m : RecordMapping (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s))) :
    Replay initial.pc (continuation initial) s (readTrace initial.pc l.scratch.base (index r k) ++ (recordEvents initial.pc)) (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) ∧
    Called l r code initial k a 26 (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) ∧
    RecordArgs l rec (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) ∧
    Discv5.Requirements.ResultRecord.ARM64.Entry (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) := by
  obtain ⟨load,c⟩ := read_run o.entry (h.cursor o platform) h.work h.idx read selector
  have path := record_call o.entry c
  have called : Called l r code initial k a 26 (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) :=
    ⟨⟨h.work,h.idx,h.limit,h.ptr,h.fixed,h.frame,h.stored⟩,rfl⟩
  have args : RecordArgs l rec (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) :=
    ⟨⟨o.arch,h.sp,h.live⟩,h.work,rfl,
      called.toHeld.lease o member⟩
  exact ⟨load.append path,called,args,args.enter o.space m⟩

theorem Here.copy (o : Start l i r code initial) (h : Here l r code initial k a 26 s)
    (member : rec ∈ r.records)
    (recordPtr : s.readReg64 .x0 = rec.ptr l)
    (length : s.readReg64 .x1 = rec.size)
    (space : a.length + rec.bytes.length ≤ (response r).payload.length)
    (platform : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
    (m : CopyMapping (copyCall initial.pc s) code) :
    Replay initial.pc (continuation initial) s (copyEvents initial.pc) (copyCall initial.pc s) ∧
    Called l r code initial k a 30 (copyCall initial.pc s) ∧
    CopyArgs l a rec (copyCall initial.pc s) ∧
    Copy.ARM64.Entry (copyCall initial.pc s) := by
  have path := copy_call o.entry (h.cursor o platform)
  have called : Called l r code initial k a 30 (copyCall initial.pc s) :=
    ⟨⟨h.work,h.idx,h.limit,h.ptr,h.fixed,h.frame,h.stored⟩,rfl⟩
  have args : CopyArgs l a rec (copyCall initial.pc s) :=
    ⟨⟨o.arch,h.sp,h.live⟩,h.ptr,recordPtr,length,
      called.toHeld.lease o member⟩
  exact ⟨path,called,args,args.enter o.space (slice o.space space) m⟩

end Discv5.NodesSend.ARM64
