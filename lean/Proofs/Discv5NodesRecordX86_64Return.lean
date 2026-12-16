import Proofs.Discv5NodesRecordX86_64Recover
import Proofs.Discv5NodesRecordReturn

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (continuation platformState Nonvolatile spills)
open Discv5.Bucket.X86_64 (offset_in)

structure ReturnLoad (l : Layout) (s : Cpu) : Prop where
  code : ∀ a, (callerCode s).Contains a → Outside l a
  link : ∀ j < 8, Outside l (s.regs.rsp + BitVec.ofNat 64 j)

structure Retained {l : Layout} (d : Descriptor l) (s u : Cpu) : Prop where
  cells : ∀ a, Outside l a → u.mem.read a = (savedMemory s d.lengthWord).read a

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

theorem Retained.image (keep : Retained d s u) (h : HeaderEntry l s) (loan : ReturnLoad l s) :
    ImageLoaded s.rip u.mem := by
  rw [ImageLoaded,← h.save.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have inside := offset_in h.save.codeValid (List.mem_range.mp hi)
  exact congrArg UInt8.ofBitVec ((keep.cells _ (loan.code _ inside)).trans
    (local_outside h.save (OnAddNode.opposite h.save.stackSeparate _ inside)))

theorem resume_exit (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (keep : Retained d s u) (pc : u.rip = sitePC s.rip 96) (live : u.ms = none)
    (sp : u.regs.rsp = l.saved.base) :
    ∃ t, Replay s.rip (continuation s) u (finishTrace s) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.mem = u.mem ∧ t.regs.rax = u.regs.rax ∧ Nonvolatile s t ∧ platformState t = platformState u := by
  have same (a : Address) (hit : (stack s).Contains a) : u.mem.read a = (savedMemory s d.lengthWord).read a :=
    keep.cells a (.saved v (by rw [← saved_region h]; exact hit))
  obtain ⟨saved,link⟩ := saved_recovered h.save same (fun j hj =>
    (keep.cells _ (loan.link j hj)).trans (local_outside h.save (by
      rw [saved_region h]
      exact fun hit => return_outside v h j hj ((Layout.stack_partition v).1.2 _ hit))))
  exact finish h.save ⟨pc,live,keep.image h loan⟩ (by rw [saved_region h]; exact sp) saved h.canonicalReturn link

end Discv5.NodesRecord.X86_64
