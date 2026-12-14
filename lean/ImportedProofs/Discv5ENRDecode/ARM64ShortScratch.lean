import ImportedProofs.Discv5ENRDecode.ARM64Frame
import ImportedProofs.Discv5ENRDecode.ARM64Gate
import ImportedProofs.Discv5ENRDecode.ARM64Restore
import Proofs.Discv5BucketARM64Saved
import Proofs.Discv5BucketARM64Memory
import ImportedProofs.Discv5ENRDecode.ARM64WriteCoverage

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Bucket.ARM64 (savedBytes saved_length saveOrder)
open Discv5.Copy.ARM64 (writeBytes_outside)

set_option maxRecDepth 8192

theorem savedFrameWord (s : State) (i : Nat) (fit : i < 6) :
    let m := s.mem.writeBytes (frameBase s) (savedBytes s 6)
    m.read64 (frameBase s + BitVec.ofNat 64 (16 * i)) = s.readReg64 (saveOrder i).1 ∧
      m.read64 (frameBase s + BitVec.ofNat 64 (16 * i) + 8) = s.readReg64 (saveOrder i).2 := by
  let shifted := s.writeReg64 .sp (s.sp - 16)
  have base : (Discv5.Bucket.ARM64.stack shifted).base = frameBase s := by
    change s.sp - 16#64 - 96#64 = s.sp - 112#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saves : savedBytes shifted 6 = savedBytes s 6 := rfl
  have loads := Discv5.Bucket.ARM64.saved_pair shifted 6 (by decide) fit
  dsimp only at loads
  rw [base, saves, ← Discv5.Bucket.ARM64.slot_second] at loads
  rcases loads with ⟨left, right⟩
  have regs : shifted.readReg64 (saveOrder i).1 = s.readReg64 (saveOrder i).1 ∧
      shifted.readReg64 (saveOrder i).2 = s.readReg64 (saveOrder i).2 := by
    have fixed : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [Discv5.Bucket.ARM64.slot, show 8 * (2 * i) = 16 * i by omega] at left right
  exact ⟨left.trans regs.1, right.trans regs.2⟩

/-- On an insufficient scratch buffer the native ARM64 entry returns status
one, restores its saved register bank and changes only its private frame. -/
theorem shortScratch {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (aligned : s.sp.toNat % 16 = 0)
    (stackWrite : ∀ i, i + 8 ≤ 96 → s.mem.canWrite (frameBase s + BitVec.ofNat 64 i) 8 = true)
    (stackRead : ∀ i < 96, (s.mem.perm (frameBase s + BitVec.ofNat 64 i)).r = true)
    (apartCode : ∀ i < (program base target).code.length, ∀ j < 96,
      base + BitVec.ofNat 64 i ≠ frameBase s + BitVec.ofNat 64 j)
    (apartScratch : ∀ i < 8, ∀ j < 96,
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ frameBase s + BitVec.ofNat 64 j)
    (scratchRead : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (short : (s.mem.read64 (s.readReg64 .x1)).toNat < 10240) :
    ∃ out, Steps (program base target) s out ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      out.status = .Running ∧ out.readReg64 .x0 = 1 ∧
      out.mem = s.mem.writeBytes (frameBase s) (savedBytes s 6) ∧
      ∀ i < 6, out.readReg64 (saveOrder i).1 = s.readReg64 (saveOrder i).1 ∧
        out.readReg64 (saveOrder i).2 = s.readReg64 (saveOrder i).2 := by
  obtain ⟨a, sa, apc, asp, arun, amem, aload, ax0, ax1, ax2⟩ :=
    saveFrame pc live loaded aligned stackWrite apartCode
  obtain ⟨b, ab, bmem, bsp, brun, bpc, _, bscratch, _⟩ := saveArguments apc arun aload
  have readB : b.mem.canRead (b.readReg64 .x20) 8 = true := by
    rw [bmem, amem, bscratch, ax1]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ scratchRead
  have capacityB : b.mem.read64 (b.readReg64 .x20) = s.mem.read64 (s.readReg64 .x1) := by
    rw [bmem, amem, bscratch, ax1, Discv5.Bucket.ARM64.read64_bytes, Discv5.Bucket.ARM64.read64_bytes s.mem]
    congr 1
    apply Discv5.Copy.ARM64.readBytes_outside
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, eq⟩
    rw [saved_length] at hj
    exact apartScratch i hi j (by omega) eq
  obtain ⟨c, bc, cmem, csp, crun, cx0, _, _, _, cpc⟩ :=
    scratchGate bpc brun (bmem.symm ▸ aload) readB
  have memory : c.mem = s.mem.writeBytes (frameBase s) (savedBytes s 6) := cmem.trans (bmem.trans amem)
  have sp : c.sp = frameBase s := csp.trans (bsp.trans asp)
  have readC : ∀ i, i + 8 ≤ 96 → c.mem.canRead (c.sp + BitVec.ofNat 64 i) 8 = true := by
    intro i fit
    rw [memory, sp]
    apply Discv5.Bucket.ARM64.read_from_byte_grants
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact writtenByte_readable (by rw [saved_length]; omega) (stackRead _ (by omega))
  have stackAligned : c.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [sp]
    exact frameBase_aligned s aligned
  rw [capacityB, if_pos short] at cpc
  obtain ⟨out, path, mem, osp, orun, opc, code, registered⟩ :=
    restoreFrame cpc crun ((cmem.trans bmem).symm ▸ aload) stackAligned readC
  refine ⟨out, appendSteps (appendSteps (appendSteps sa ab) bc) path, ?_, ?_, orun, code.trans cx0,
    mem.trans memory, ?_⟩
  · rw [opc, memory, sp]
    have link := (savedFrameWord s 0 (by decide)).2
    change _ = s.readReg64 .lr at link
    simpa using link
  · rw [osp, sp, frameBase]
    exact BitVec.sub_add_cancel _ _
  · intro i fit
    obtain ⟨first, second⟩ := registered i fit
    rw [memory, sp] at first second
    obtain ⟨x, y⟩ := savedFrameWord s i fit
    exact ⟨first.trans x, second.trans y⟩

end Discv5.ENRDecode.ARM64
