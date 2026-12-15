import Proofs.Discv5OnAddNodeARM64Eager

namespace Discv5.OnAddNode.ARM64

open Arm64 Discv5.Baseline

structure CopyResume (l : Layout) (s t : State) : Prop where
  pc : t.pc = sitePC s.pc 23
  live : t.status = .Running
  sp : t.sp = l.childSP
  work : t.readReg64 (.gpr 28) = l.workspace.base
  record : t.readReg64 (.gpr 21) = l.record.base
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  platform : NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s
  bytes : RecordAt (recordView l t.mem.read8) l.wire
  frame : ∀ a, ¬l.record.Contains a → t.mem.cells a = (spilled s).cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  eager : ∀ a, s.mem.isLazyFree a = false → t.mem.isLazyFree a = false

theorem copy_run (proof : Equal Copy.ARM64.requirements)
    {l : Layout} {s t : State} (v : l.Valid) (h : HeaderEntry l s)
    (small : l.wire.size ≤ 300) (loan : CopyLoad l s) (site : CopySite l s t) :
    ∃ u trace, Copy.ARM64.Completed t u trace ∧
      trace.length = Target.arm64.copySteps l.wire.size ∧ CopyResume l s u := by
  have entry := site.entry v h small loan
  have count : Copy.ARM64.size t = l.wire.size := by
    rw [Copy.ARM64.size,site.len,Layout.lengthWord,Layout.source_count v]
  obtain ⟨u,trace,done,kept,steps,frame,perm,raw⟩ :=
    copied proof v small site.header site.event site.dst site.src count entry
  have sp : u.sp = t.sp := by have eq := congrArg State.sp kept; exact eq
  have work : u.readReg64 (.gpr 28) = t.readReg64 (.gpr 28) :=
    congrArg (fun z => z.readReg64 (.gpr 28)) kept
  have record : u.readReg64 (.gpr 21) = t.readReg64 (.gpr 21) :=
    congrArg (fun z => z.readReg64 (.gpr 21)) kept
  have x18 : u.readReg64 (.gpr 18) = t.readReg64 (.gpr 18) :=
    congrArg (fun z => z.readReg64 (.gpr 18)) kept
  have platform : NodeFind.ARM64.keptMachine u = NodeFind.ARM64.keptMachine t :=
    by have eq := congrArg NodeFind.ARM64.keptMachine kept; exact eq
  refine ⟨u,trace,done,steps,done.2.1.trans site.ret,done.2.2,sp.trans site.sp,
    work.trans site.work,record.trans site.record,x18.trans site.x18,platform.trans site.platform,
    raw,?_,fun a => (perm a).trans (site.perm a),copy_eager site entry done⟩
  intro a out
  exact (frame a (fun hit => out ((Layout.record_payload v small).2 a hit))).trans (site.frame a out)

end Discv5.OnAddNode.ARM64
