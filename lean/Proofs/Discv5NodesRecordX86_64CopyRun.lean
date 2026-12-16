import Proofs.Discv5NodesRecordX86_64CopyLoan

namespace Discv5.NodesRecord.X86_64

open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (Grants)
open Discv5.NodeAdd.X86_64 (platformState spills)

structure CopyResume {l : Layout} (d : Descriptor l) (s t : Cpu) : Prop where
  pc : t.rip = sitePC s.rip 35
  live : t.ms = none
  sp : t.regs.rsp = l.saved.base
  work : t.regs.r15 = l.workspace.base
  record : t.regs.r13 = l.record.base
  platform : platformState t = platformState s
  request : t.regs.rbp = l.request.base
  lookup : t.regs.r12 = l.lookup
  bytes : RecordAt (recordView l t.mem.read) d.wire
  frame : ∀ a, ¬l.record.Contains a → ¬l.link.Contains a → t.mem.read a = (savedMemory s d.lengthWord).read a

theorem copy_run (proof : Equal Copy.X86_64.requirements)
    {l : Layout} {d : Descriptor l} {s t : Cpu} {g : Grants} (v : l.Valid) (h : HeaderEntry l s)
    (small : d.wire.size ≤ 300) (loan : CopyLoad l g s) (site : CopySite d s t) :
    ∃ u trace, Copy.X86_64.Completed t u trace ∧
      trace.length = Target.x86_64.copySteps d.wire.size ∧ CopyResume d s u := by
  have entry := site.entry v h small loan
  have count : t.regs.rdx.toNat = d.wire.size := by
    rw [site.len,Descriptor.lengthWord,d.source_count v]
  obtain ⟨u,trace,done,kept,sp,live,steps,frame,raw⟩ :=
    copied (d := d) proof v site.header site.event site.dst site.src count entry
  have work : u.regs.r15 = t.regs.r15 := congrArg (fun z => z.regs.r15) kept
  have record : u.regs.r13 = t.regs.r13 := congrArg (fun z => z.regs.r13) kept
  have request : u.regs.rbp = t.regs.rbp := congrArg (fun z => z.regs.rbp) kept
  have lookup : u.regs.r12 = t.regs.r12 := congrArg (fun z => z.regs.r12) kept
  have platform : platformState u = platformState t := by have eq := congrArg platformState kept; exact eq
  refine ⟨u,trace,done,steps,done.2.trans site.ret,live,?_,work.trans site.work,record.trans site.record,
    platform.trans site.platform,
    request.trans site.request,lookup.trans site.lookup,raw,?_⟩
  · have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [sp,site.sp,← eq]
    exact BitVec.sub_add_cancel _ _
  · intro a out away
    exact (frame a (fun hit => out ((d.record_payload v small).2 a hit))).trans (site.frame a out away)

end Discv5.NodesRecord.X86_64
