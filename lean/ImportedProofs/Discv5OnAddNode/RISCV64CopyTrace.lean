import ImportedProofs.Discv5OnAddNode.RISCV64History

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)
open Discv5.Bucket.RISCV64 (stack stackPointer slotAddress)

set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {t : Machine}
    {e : Entry l p base s linked} {f : Entry l p base t linked}

theorem wrapper_trace (e : Entry l p base s linked) (f : Entry l p base t linked)
    (history : History) : history.wrapper l s base = history.wrapper l t base := by
  have sp := e.header.sp.trans f.header.sp.symm
  have slots (n : Nat) : slotAddress s n = slotAddress t n := by
    simp only [slotAddress,stack,sp]
  have pushes (n : Nat) : spillTrace s base n = spillTrace t base n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [spillTrace,ih,slots]
  have first : observed s base (siteAt 0) = observed t base (siteAt 0) := rfl
  have start : prefixTrace l s base = prefixTrace l t base := by rw [prefixTrace,prefixTrace,first,pushes]
  have last : exitTrace s base = exitTrace t base := by simp only [exitTrace,restoreTrace,slots]
  cases history <;> simp only [History.wrapper,start,last]

theorem copy_trace {ba bb : List Copy.RISCV64.Access} {ea eb : Trace} {u w : Machine}
    (a : Front e ba ea u) (b : Front f bb eb w) : ba = bb := by
  have left := a.copySite
  have right := b.copySite
  have same : Copy.RISCV64.SamePublic a.a b.a := by
    refine ⟨?_,?_,?_,left.sp.trans right.sp.symm,?_⟩
    · simp [Copy.RISCV64.pointer,left.dst,right.dst]
    · simp [Copy.RISCV64.sourcePointer,left.src,right.src]
    · simp [Copy.RISCV64.count,left.len,right.len]
    · simp [Copy.RISCV64.link,left.ret,right.ret]
  have trace := RISCV64.discv5_copy.equal.publicTrace
  simp only [Copy.RISCV64.requirements] at trace
  exact (trace _ _ _ _ _ _ _ _ a.copyEntry b.copyEntry same a.copied b.copied).1

end Discv5.OnAddNode.RISCV64
