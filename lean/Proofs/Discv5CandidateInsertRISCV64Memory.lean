import Proofs.Discv5CandidateInsertRISCV64Execute

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement patchWord patch_word_frame patch_word_outside word_regs)

theorem Frame.patchWord {p : Placement} {s t : Machine} {base a : Address} (entry : Entry p s base)
    (frame : Frame p s t) (word : Address)
    (owned : ∀ i < 8, Writable s (a + BitVec.ofNat 64 i)) (aligned : a.toNat % 8 = 0) :
    Frame p s (Discv5.Bucket.RISCV64.patchWord t (p.physical a) word) := by
  have contiguous (i : Nat) (fit : i < 8) := entry.platform.contiguous a owned aligned i fit
  have memory := patch_word_frame (s := t) (physical := p.physical a) (value := word) (fun i fit => by
    rw [← contiguous i fit]
    exact (entry.platform.writeGrant _ (owned i fit)).2)
  have regs : Kept t (Discv5.Bucket.RISCV64.patchWord t (p.physical a) word) :=
    ⟨fun _ _ => by rw [word_regs], rfl, rfl, rfl, rfl⟩
  refine ⟨⟨frame.stable.1.trans regs, frame.stable.2.trans memory⟩, ?_,
    by rw [word_regs]; exact frame.a3,by rw [word_regs]; exact frame.a4⟩
  intro physical outside
  have same := patch_word_outside (s := t) (physical := p.physical a) (value := word) (addr := physical)
    (fun i fit alias => outside ⟨_, owned i fit, (contiguous i fit).trans alias.symm⟩)
  exact same.trans (frame.outside physical outside)

theorem Frame.inputByte {p : Placement} {s t : Machine} {base a : Address}
    (entry : Entry p s base) (frame : Frame p s t) (reads : Readable p s a)
    (outside : ¬Writable s a) :
    (Discv5.Bucket.RISCV64.view p t).byteAt a = (Discv5.Bucket.RISCV64.view p s).byteAt a := by
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply frame.outside
  rintro ⟨address, owns, alias⟩
  have distinct : address ≠ a := fun same => outside (same ▸ owns)
  exact entry.platform.backingSeparate address a distinct owns (.inl reads) alias

end Discv5.CandidateInsert.RISCV64
