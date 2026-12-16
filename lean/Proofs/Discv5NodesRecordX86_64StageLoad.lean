import Proofs.Discv5NodesRecordX86_64Stage
import Proofs.Discv5NodesRecordX86_64Return
import Proofs.Discv5NodesRecordX86_64Arrive

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (Grants code)
open Discv5.Bucket.X86_64 (offset_in)

def stageReturn : Field → Site
  | .identifier => 74
  | .key => 78

structure StageLoad (l : Layout) (g : Grants) (s : Cpu) : Prop where
  clear : s.flags.df = false
  image : Copy.X86_64.ImageLoaded (childPC s.rip .copy) s.mem
  outer : ∀ a, (copyCode s).Contains a → Outside l a
  valid : (copyCode s).Valid
  workSep : (copyCode s).Disjoint l.workspace
  stackSep : (copyCode s).Disjoint l.stack
  returnSep : ∀ f, ¬(copyCode s).Contains (sitePC s.rip (stageReturn f))
  returnCanonical : ∀ f, canonical (sitePC s.rip (stageReturn f)) = true
  returnGrant : ∀ f, g.executable (sitePC s.rip (stageReturn f))
  exec : ∀ a, (copyCode s).Contains a → g.executable a
  read : ∀ a, l.output.Contains a → g.readable a
  readStack : ∀ a, l.stack.Contains a → g.readable a
  write : ∀ a, l.workspace.Contains a → g.writable a

variable {l : Layout} {d : Descriptor l} {s t : Cpu} {g : Grants}

theorem Retained.outer (keep : Retained d s t) (v : l.Valid) (h : HeaderEntry l s)
    (a : Address) (out : Outside l a) (k : ¬l.stack.Contains a) : t.mem.read a = s.mem.read a := by
  have save : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun hit => k ((Layout.stack_partition v).1.2 a hit)
  exact (keep.cells a out).trans (local_outside h.save save)

theorem stage_access {f : Field} (v : l.Valid) (h : HeaderEntry l s)
    (loan : StageLoad l g s) (keep : Retained d s t)
    (df : t.flags.df = s.flags.df)
    (pc : t.rip = childPC s.rip .copy) (live : t.ms = none)
    (dst : t.regs.rdi = (f.dest l).base) (src : t.regs.rsi = (f.source l).base)
    (len : t.regs.rdx = BitVec.ofNat 64 f.width) (sp : t.regs.rsp = l.childSP)
    (ret : Copy.X86_64.continuation t = sitePC s.rip (stageReturn f)) :
    Copy.X86_64.Entry g t := by
  have clear : t.flags.df = false := df.trans loan.clear
  have text : code t = copyCode s := by rw [code,pc]; rfl
  have image : Copy.X86_64.ImageLoaded t.rip t.mem := by
    rw [pc,Copy.X86_64.ImageLoaded,← loan.image]
    unfold Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    have inside := offset_in loan.valid (i := i) (List.mem_range.mp hi)
    exact congrArg UInt8.ofBitVec (keep.outer v h _
      (loan.outer _ inside) (loan.stackSep _ inside))
  refine stage_entry (f := f) v h.target live clear dst src len sp image ?_ ?_ ?_ ?_ ?_
    ?_ loan.read loan.readStack loan.write
  · rw [text]; exact loan.valid
  · rw [text]; exact loan.workSep
  · rw [text,ret]; exact loan.returnSep f
  · rw [ret]; exact loan.returnCanonical f
  · rw [ret]; exact loan.returnGrant f
  · rw [text]; exact loan.exec

end Discv5.NodesRecord.X86_64
