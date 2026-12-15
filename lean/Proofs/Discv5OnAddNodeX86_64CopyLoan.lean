import Proofs.Discv5OnAddNodeX86_64Arrive

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (Grants code)
open Discv5.Bucket.X86_64 (offset_in)

def copyCode (s : Cpu) : Region := ⟨childPC s.rip .copy,Copy.Image.x86_64.length⟩

structure CopyLoad (l : Layout) (g : Grants) (s : Cpu) : Prop where
  clear : s.flags.df = false
  image : Copy.X86_64.ImageLoaded (childPC s.rip .copy) s.mem
  valid : (copyCode s).Valid
  workSep : (copyCode s).Disjoint l.workspace
  stackSep : (copyCode s).Disjoint l.stack
  returnSep : ¬(copyCode s).Contains (sitePC s.rip 20)
  returnCanonical : canonical (sitePC s.rip 20) = true
  returnGrant : g.executable (sitePC s.rip 20)
  exec : ∀ a, (copyCode s).Contains a → g.executable a
  read : ∀ a, l.event.Contains a → g.readable a
  readStack : ∀ a, l.stack.Contains a → g.readable a
  write : ∀ a, l.workspace.Contains a → g.writable a

variable {l : Layout} {s t : Cpu} {g : Grants}

theorem CopySite.outside (site : CopySite l s t) (v : l.Valid) (h : HeaderEntry l s)
    (a : Address) (w : ¬l.record.Contains a) (k : ¬l.stack.Contains a) : t.mem.read a = s.mem.read a := by
  have save : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun hit => k ((Layout.stack_partition v).1.2 a hit)
  exact (site.frame a w (fun hit => k ((Layout.stack_partition v).2.1.2 a hit))).trans
    (spills_outside h.save 6 (by decide) save)

theorem CopySite.entry (site : CopySite l s t) (v : l.Valid) (h : HeaderEntry l s)
    (small : l.wire.size ≤ 300) (loan : CopyLoad l g s) : Copy.X86_64.Entry g t := by
  have df := congrArg (fun x => x.2.2.1) site.platform
  have clear : t.flags.df = false := df.trans loan.clear
  have text : code t = copyCode s := by rw [code,site.pc]; rfl
  have image : Copy.X86_64.ImageLoaded t.rip t.mem := by
    rw [site.pc,Copy.X86_64.ImageLoaded,← loan.image]
    unfold Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    have inside := offset_in loan.valid (i := i) (List.mem_range.mp hi)
    exact congrArg UInt8.ofBitVec (site.outside v h _
      (fun hit => loan.workSep _ inside ((Layout.record_inside v).2 _ hit)) (loan.stackSep _ inside))
  refine copy_entry v h.target small site.live clear site.dst site.src site.len site.sp image ?_ ?_ ?_ ?_ ?_
    ?_ loan.read loan.readStack loan.write
  · rw [text]; exact loan.valid
  · rw [text]; exact loan.workSep
  · rw [text,site.ret]; exact loan.returnSep
  · rw [site.ret]; exact loan.returnCanonical
  · rw [site.ret]; exact loan.returnGrant
  · rw [text]; exact loan.exec

end Discv5.OnAddNode.X86_64
