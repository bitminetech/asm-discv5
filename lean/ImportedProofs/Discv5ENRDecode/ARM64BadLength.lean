import ImportedProofs.Discv5ENRDecode.ARM64Admission
import ImportedProofs.Discv5ENRDecode.ARM64ShortScratch

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Bucket.ARM64 (savedBytes saveOrder write_bytes_preserves_read)
open Discv5.Zero.ARM64 (fill Within ImageLoaded Away)

set_option maxRecDepth 8192

/-- Under the caller's frame and buffer separation conditions, the native
bad-length branch returns with the complete result cleared and the frame restored. -/
theorem badLength {base : BitVec 64} {target : Callee → BitVec 64} {s a : State}
    {imm : BitVec 26}
    (entry : Steps (program base target) s a)
    (pc : a.pc = base + 0x1c) (live : a.status = .Running)
    (loaded : (program base target).CodeLoaded a.mem)
    (frame : a.mem = s.mem.writeBytes (frameBase s) (savedBytes s 6))
    (sp : a.sp = frameBase s) (aligned : s.sp.toNat % 16 = 0)
    (stackRead : ∀ i, i + 8 ≤ 96 → a.mem.canRead (a.sp + BitVec.ofNat 64 i) 8 = true)
    (stackApart : ∀ i < 96, ¬ Within (a.readReg64 .x2) 3208 (a.sp + BitVec.ofNat 64 i))
    (scratch : a.mem.canRead (a.readReg64 .x1) 8 = true)
    (enough : 10240 ≤ (a.mem.read64 (a.readReg64 .x1)).toNat)
    (count : a.mem.canRead (a.readReg64 .x0 + 16) 8 = true)
    (invalid : let n := (a.mem.read64 (a.readReg64 .x0 + 16)).toNat; n = 0 ∨ 300 < n)
    (outWrite : a.mem.canWrite (a.readReg64 .x2) 3208 = true)
    (zeroImage : ImageLoaded (target .zero) a.mem)
    (zeroReturn : ZeroLink base target)
    (validOut : (a.readReg64 .x2).toNat + 3208 ≤ 2 ^ 64)
    (zeroApart : Away (target .zero) (a.readReg64 .x2) 3208)
    (imageApart : ∀ i < (program base target).code.length,
      ¬ Within (a.readReg64 .x2) 3208 (base + BitVec.ofNat 64 i))
    (countApart : ∀ i < 8, ¬ Within (a.readReg64 .x2) 3208
      (a.readReg64 .x0 + 16 + BitVec.ofNat 64 i))
    (disp : target .zero - (base + 0x44) = imm.signExtend 64 <<< 2) :
    ∃ out, Steps (program base target) s out ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      out.status = .Running ∧ out.readReg64 .x0 = 4 ∧
      out.mem = fill (s.mem.writeBytes (frameBase s) (savedBytes s 6)) (a.readReg64 .x2) 3208 ∧
      ∀ i < 6, out.readReg64 (saveOrder i).1 = s.readReg64 (saveOrder i).1 ∧
        out.readReg64 (saveOrder i).2 = s.readReg64 (saveOrder i).2 := by
  obtain ⟨t, path, memory, tsp, trun, tx0, _, _, _, tpc⟩ :=
    admitRecord pc live loaded scratch enough count outWrite zeroImage zeroReturn validOut
      (by rw [sp]; exact frameBase_aligned s aligned) zeroApart
      imageApart countApart disp
  rw [if_pos invalid] at tpc
  have read : ∀ i, i + 8 ≤ 96 → t.mem.canRead (t.sp + BitVec.ofNat 64 i) 8 = true := by
    intro i fit
    rw [memory, tsp]
    exact write_bytes_preserves_read _ _ _ _ _ (stackRead i fit)
  have stackAligned : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [tsp, sp]
    exact frameBase_aligned s aligned
  have sameWord (i : Nat) (fit : i + 8 ≤ 96) :
      t.mem.read64 (t.sp + BitVec.ofNat 64 i) =
        (s.mem.writeBytes (frameBase s) (savedBytes s 6)).read64
          (frameBase s + BitVec.ofNat 64 i) := by
    rw [memory, tsp]
    have apart (j : Nat) (hj : j < 8) :
        ¬ Within (a.readReg64 .x2) 3208
          (a.sp + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stackApart (i + j) (by omega)
    rw [fillReadWord (m := a.mem) apart, frame, sp]
  have tLoaded := memory.symm ▸ fillCode loaded imageApart
  obtain ⟨out, returned, outMem, osp, orun, opc, ox0, regs⟩ :=
    restoreFrame tpc trun tLoaded stackAligned read
  refine ⟨out, appendSteps (appendSteps entry path) returned, ?_, ?_, orun, ox0.trans tx0,
    outMem.trans (memory.trans (by rw [frame])), ?_⟩
  · rw [opc]
    have link := (savedFrameWord s 0 (by decide)).2
    change _ = s.readReg64 .lr at link
    simpa using (sameWord 8 (by decide)).trans (by simpa using link)
  · rw [osp, tsp, sp, frameBase]
    exact BitVec.sub_add_cancel _ _
  · intro i fit
    obtain ⟨first, second⟩ := regs i fit
    obtain ⟨left, right⟩ := savedFrameWord s i fit
    rw [sameWord (16 * i) (by omega)] at first
    rw [show t.sp + BitVec.ofNat 64 (16 * i) + 8 =
      t.sp + BitVec.ofNat 64 (16 * i + 8) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl,
      sameWord (16 * i + 8) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc] at second
    exact ⟨first.trans left, second.trans right⟩

end Discv5.ENRDecode.ARM64
