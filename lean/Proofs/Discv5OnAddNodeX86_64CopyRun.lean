import Proofs.Discv5OnAddNodeX86_64CopyLoan

namespace Discv5.OnAddNode.X86_64

open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (Grants)
open Discv5.NodeAdd.X86_64 (platformState spills)

structure CopyResume (l : Layout) (s t : Cpu) : Prop where
  pc : t.rip = sitePC s.rip 20
  live : t.ms = none
  sp : t.regs.rsp = l.saved.base
  work : t.regs.r15 = l.workspace.base
  record : t.regs.r12 = l.record.base
  platform : platformState t = platformState s
  bytes : RecordAt (recordView l t.mem.read) l.wire
  frame : ∀ a, ¬l.record.Contains a → ¬l.link.Contains a → t.mem.read a = (spills s 6).read a

theorem copy_run (proof : Equal Copy.X86_64.requirements)
    {l : Layout} {s t : Cpu} {g : Grants} (v : l.Valid) (h : HeaderEntry l s)
    (small : l.wire.size ≤ 300) (loan : CopyLoad l g s) (site : CopySite l s t) :
    ∃ u trace, Copy.X86_64.Completed t u trace ∧
      trace.length = Target.x86_64.copySteps l.wire.size ∧ CopyResume l s u := by
  have entry := site.entry v h small loan
  have count : t.regs.rdx.toNat = l.wire.size := by
    rw [site.len,Layout.lengthWord,Layout.source_count v]
  obtain ⟨u,trace,done,kept,sp,live,steps,frame,raw⟩ :=
    copied proof v site.header site.event site.dst site.src count entry
  have work : u.regs.r15 = t.regs.r15 := congrArg (fun z => z.regs.r15) kept
  have record : u.regs.r12 = t.regs.r12 := congrArg (fun z => z.regs.r12) kept
  have platform : platformState u = platformState t := by have eq := congrArg platformState kept; exact eq
  refine ⟨u,trace,done,steps,done.2.trans site.ret,live,?_,work.trans site.work,record.trans site.record,
    platform.trans site.platform,raw,?_⟩
  · have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [sp,site.sp,← eq]
    exact BitVec.sub_add_cancel _ _
  · intro a out away
    exact (frame a (fun hit => out ((Layout.record_payload v small).2 a hit))).trans (site.frame a out away)

end Discv5.OnAddNode.X86_64
