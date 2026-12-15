import Proofs.Discv5OnAddNodeX86_64Select
import Proofs.Discv5OnAddNodeReturn

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (continuation platformState Nonvolatile spills)
open Discv5.Bucket.X86_64 (offset_in)

structure ReturnLoad (l : Layout) (s : Cpu) : Prop where
  code : ∀ a, (callerCode s).Contains a → Outside l a
  link : ∀ j < 8, Outside l (s.regs.rsp + BitVec.ofNat 64 j)

structure Retained (l : Layout) (s u : Cpu) : Prop where
  cells : ∀ a, Outside l a → u.mem.read a = (spills s 6).read a

variable {l : Layout} {s u : Cpu}

theorem Retained.image (keep : Retained l s u) (h : HeaderEntry l s) (loan : ReturnLoad l s) :
    ImageLoaded s.rip u.mem := by
  rw [ImageLoaded,← h.save.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have inside := offset_in h.save.codeValid (List.mem_range.mp hi)
  exact congrArg UInt8.ofBitVec ((keep.cells _ (loan.code _ inside)).trans
    (spills_outside h.save 6 (by decide) (opposite h.save.stackSeparate _ inside)))

theorem resume_exit (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (keep : Retained l s u) (pc : u.rip = sitePC s.rip 31) (live : u.ms = none)
    (sp : u.regs.rsp = l.saved.base) :
    ∃ t, Replay s.rip (continuation s) u (finishTrace s) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.mem = u.mem ∧ t.regs.rax = u.regs.rax ∧ Nonvolatile s t ∧ platformState t = platformState u := by
  have same (a : Address) (hit : (stack s).Contains a) : u.mem.read a = (frameState s).mem.read a :=
    keep.cells a (.saved v (by rw [← saved_region h]; exact hit))
  obtain ⟨saved,link⟩ := saved_after h.save same (fun j hj => keep.cells _ (loan.link j hj)) h.linkExtent
  exact finish h.save ⟨pc,live,keep.image h loan⟩ (by rw [saved_region h]; exact sp) saved h.canonicalReturn link

end Discv5.OnAddNode.X86_64
