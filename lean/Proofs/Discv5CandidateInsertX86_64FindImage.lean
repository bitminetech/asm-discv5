import Proofs.Discv5CandidateInsertX86_64FindCall

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem Frame.findImage {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    Discv5.CandidateFind.X86_64.ImageLoaded (findPC s.rip) m := by
  change Discv5.CandidateFind.X86_64.memoryImage (findPC s.rip) m = _
  refine Eq.trans ?_ entry.findImage
  unfold Discv5.CandidateFind.X86_64.memoryImage
  apply List.map_congr_left
  intro i member
  rw [frame]
  intro inStack
  have region : (⟨findPC s.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ : Region) ∈ code s.rip := by simp [code]
  have valid := entry.codeValid _ region
  exact (entry.writableSeparate _ (List.mem_append_left _ region)).1 _
    (offset_in valid (List.mem_range.mp member)) inStack

end Discv5.CandidateInsert.X86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)

theorem Frame.lookupByte {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (p : Address) (inside : (lookupLoan s).Contains p) : m.read p = s.mem.read p := by
  exact frame p (fun hit => entry.stackLookup p inside hit)

theorem Frame.countWord {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q (countAddress s) = s.mem.readSize .q (countAddress s) := by
  apply read_word_unchanged
  intro i hi
  apply frame.lookupByte entry
  have loan := entry.lookupValid
  have offset : countAddress s + BitVec.ofNat 64 i = lookup s + BitVec.ofNat 64 (48 + i) := by
    simp only [countAddress, BitVec.ofNat_add]
    rw [BitVec.add_assoc]
  rw [offset]
  exact offset_in loan (by change 48 + i < Discv5.Reference.CandidateFind.lookupSize; simp [Discv5.Reference.CandidateFind.lookupSize, Discv5.Reference.CandidateFind.arrayOffset, Discv5.Reference.CandidateFind.capacity, Discv5.Reference.CandidateFind.slotSize]; omega)

end Discv5.CandidateInsert.X86_64
