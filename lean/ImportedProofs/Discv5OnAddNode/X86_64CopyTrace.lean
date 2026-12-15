import ImportedProofs.Discv5OnAddNode.X86_64History

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)
open Discv5.NodeAdd.X86_64 (observe spillAddress)

set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

variable {l : Layout} {s : Cpu} {mode : LinkLayout} {t : Cpu}
    {e : Entry l s mode} {f : Entry l t mode}

theorem wrapper_trace (e : Entry l s mode) (f : Entry l t mode) (pc : s.rip = t.rip)
    (history : History) : history.wrapper l s = history.wrapper l t := by
  have sp := e.header.sp.trans f.header.sp.symm
  have first (u : Cpu) : observe (afterPush u 6) (instructionAt 6) = event u.rip 6 := rfl
  have start : prefixTrace l s = prefixTrace l t := by
    simp only [prefixTrace,prologueTrace,prologueEvent,guardTrace,first,spillAddress,sp,pc]
  have last : finishTrace s = finishTrace t := by
    simp only [finishTrace,popTrace,popEvent,spillAddress,sp,pc]
  cases history <;> simp only [History.wrapper,start,last,pc]

theorem copy_trace {ba bb : List Copy.X86_64.Observation} {ea eb : List Observation} {u w : Cpu}
    (a : Front e ba ea u) (b : Front f bb eb w) (pc : s.rip = t.rip) : ba = bb := by
  have left := a.copySite
  have right := b.copySite
  have same : Copy.X86_64.PublicEq a.a b.a := by
    exact ⟨by rw [left.pc,right.pc,pc],left.dst.trans right.dst.symm,left.src.trans right.src.symm,
      left.len.trans right.len.symm,left.sp.trans right.sp.symm,
      by rw [left.ret,right.ret,pc]⟩
  have trace := X86_64.discv5_copy.equal.publicTrace
  simp only [Copy.X86_64.requirements] at trace
  exact (trace _ _ _ _ _ _ _ _ a.copyEntry b.copyEntry same a.copied b.copied).1

end Discv5.OnAddNode.X86_64
