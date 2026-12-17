import ImportedProofs.Discv5NodesSend.X86_64Compare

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
variable {initial s t : Cpu} {auth auth' : MsgFinish.X86_64.Authority}

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))} {other v v' : Cpu} {e f : Trace}
variable (a : Interface auth r c initial) (b : Interface auth' r c' other)
    (same : Comparable c c' initial other)

include same
theorem iteration_trace {j : Nat} {rec : Record} {d g : Round} {s' u u' w w' : Cpu}
    (p1 : CopiedAt auth l r initial j rec d s u w)
    (p2 : CopiedAt auth' l r other j rec g s' u' w') (branch : d.branch = g.branch) :
    d = g := by
  have eq1 : Discv5.Requirements.ResultRecord.X86_64.PublicEq (recordCall initial.rip (picked initial.rip rec.selector s)) (recordCall other.rip (picked other.rip rec.selector s')) := by
    have left := p1.recordArgs
    have right := p2.recordArgs
    refine ⟨congrArg (fun base => childPC base .record) same.start,left.selector.trans right.selector.symm,?_,left.sp.trans right.sp.symm,
      fun _ => ⟨left.work.trans right.work.symm,left.state.trans right.state.symm⟩⟩
    ·
      have ret (i s : Cpu) : Discv5.Model.ResultRecord.X86_64.link (recordCall i.rip (picked i.rip rec.selector s)) = sitePC i.rip 26 :=
        Bucket.X86_64.read_write_word _ _ _
      rw [ret,ret,same.start]
  have tr1 := links.record.publicTrace _ _ _ _ _ _ _ _
    p1.recordEntry p2.recordEntry eq1 p1.recordRun p2.recordRun
  have eq2 : Copy.X86_64.PublicEq (copyCall initial.rip u) (copyCall other.rip u') := by
    have left := p1.copyArgs
    have right := p2.copyArgs
    refine ⟨congrArg (fun base => childPC base .copy) same.start,left.ptr.trans right.ptr.symm,left.src.trans right.src.symm,
      left.count.trans right.count.symm,left.sp.trans right.sp.symm,?_⟩
    ·
      have ret (i s : Cpu) : Copy.X86_64.continuation (copyCall i.rip s) = sitePC i.rip 29 :=
        Bucket.X86_64.read_write_word _ _ _
      rw [ret,ret,same.start]
  have tr2 := links.copy.publicTrace _ _ _ _ _ _ _ _
    p1.copyEntry p2.copyEntry eq2 p1.copyRun p2.copyRun
  have step1 : d.toRecord = g.toRecord := by rw [p1.toRecord,p2.toRecord,same.start,stack,stack,same.stack]
  have step2 : d.toCopy = g.toCopy := by rw [p1.toCopy,p2.toCopy,same.start,stack,stack,same.stack]
  have step3 : d.advance = g.advance := by rw [p1.advance,p2.advance,same.start]
  cases d
  cases g
  simp only [Round.mk.injEq]
  exact ⟨branch,step1,tr1,step2,tr2.1,step3⟩

theorem rounds_trace {ds gs : List Round} {b c₀ : Opening}
    (p1 : Walked auth l r initial b ds)
    (p2 : Walked auth' l r other c₀ gs)
    (eq : ds.length = gs.length) : ds = gs := by
  refine List.ext_getElem eq ?_
  intro j j1 j2
  obtain ⟨b1,_,s,u,w,data⟩ := p1.parts j j1
  obtain ⟨b2,_,s',u',w',data'⟩ := p2.parts j j2
  exact iteration_trace same data data' (by rw [b1,b2,same.start])

end Discv5.NodesSend.X86_64
