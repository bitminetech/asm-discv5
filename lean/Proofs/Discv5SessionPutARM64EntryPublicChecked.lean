import Proofs.Discv5SessionPutARM64FindEntryPrologue
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_reaches_checked_find {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (0 : Site)) (pb : b.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lowerA : 96 ≤ a.sp.toNat) (lowerB : 96 ≤ b.sp.toNat)
    (alignedA : a.sp.toNat % 16 = 0) (alignedB : b.sp.toNat % 16 = 0)
    (separateA : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (separateB : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writableA : ∀ k < 12, a.mem.canWrite ((Discv5.Bucket.ARM64.stack a).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (writableB : ∀ k < 12, b.mem.canWrite ((Discv5.Bucket.ARM64.stack b).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (apartA : PublicInputsOutside a) (apartB : PublicInputsOutside b)
    (entryA : Discv5.SessionFind.ARM64.Entry (findEntryProxy base a))
    (entryB : Discv5.SessionFind.ARM64.Entry (findEntryProxy base b))
    (findApartA : ∀ v, v.pc = sitePC base (15 : Site) → ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 (Discv5.SessionFind.ARM64.sitePC (linkedFind v).pc i+BitVec.ofNat 64 j))
    (findApartB : ∀ v, v.pc = sitePC base (15 : Site) → ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 (Discv5.SessionFind.ARM64.sitePC (linkedFind v).pc i+BitVec.ofNat 64 j))
    (compareApartA : ∀ v, v.pc = sitePC base (15 : Site) → ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 (Discv5.SessionFind.ARM64.target (linkedFind v).pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j))
    (compareApartB : ∀ v, v.pc = sitePC base (15 : Site) → ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 (Discv5.SessionFind.ARM64.target (linkedFind v).pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j))
    (pub : EntryPublicEq base a b) :
    ∃ head va vb, Replay base stop a head va ∧ Replay base stop b head vb ∧
      head = prologueEvents a base ++ argEvents base 0 8 ∧
      va.pc = sitePC base (15 : Site) ∧ vb.pc = sitePC base (15 : Site) ∧
      va.status = .Running ∧ vb.status = .Running ∧ CallPublicEq va vb ∧
      ImageLoaded base va.mem ∧ ImageLoaded base vb.mem ∧
      Discv5.SessionFind.ARM64.Entry (linkedFind va) ∧ Discv5.SessionFind.ARM64.Entry (linkedFind vb) ∧
      va.mem = a.mem.writeBytes (Discv5.Bucket.ARM64.stack a).base (Discv5.Bucket.ARM64.savedBytes a 6) ∧
      vb.mem = b.mem.writeBytes (Discv5.Bucket.ARM64.stack b).base (Discv5.Bucket.ARM64.savedBytes b 6) ∧
      va.sp = (Discv5.Bucket.ARM64.stack a).base ∧ vb.sp = (Discv5.Bucket.ARM64.stack b).base ∧
      va.readReg64 (.gpr 28) = a.readReg64 .x0 ∧ vb.readReg64 (.gpr 28) = b.readReg64 .x0 ∧
      va.readReg64 (.gpr 19) = a.readReg64 .x1 ∧ vb.readReg64 (.gpr 19) = b.readReg64 .x1 ∧
      va.readReg64 (.gpr 20) = a.readReg64 .x2 ∧ vb.readReg64 (.gpr 20) = b.readReg64 .x2 ∧
      va.readReg64 (.gpr 21) = a.readReg64 .x3 ∧ vb.readReg64 (.gpr 21) = b.readReg64 .x3 ∧
      va.readReg64 (.gpr 22) = a.readReg64 .x4 ∧ vb.readReg64 (.gpr 22) = b.readReg64 .x4 ∧
      va.readReg64 .x0 = a.readReg64 .x0 ∧ vb.readReg64 .x0 = b.readReg64 .x0 ∧
      va.readReg64 .x1 = a.readReg64 .x1 ∧ vb.readReg64 .x1 = b.readReg64 .x1 ∧
      va.readReg64 .x2 = a.readReg64 .x2 ∧ vb.readReg64 .x2 = b.readReg64 .x2 := by
  obtain ⟨head,va,vb,runA,runB,headEq,vapc,vbpc,statusA,statusB,callPub,memA,memB,spA,spB,a28,b28,a19,b19,a20,b20,a21,b21,a22,b22,a0,b0,a1,b1,a2,b2⟩ :=
    entry_public_reaches_call la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB pub
  have imageA : ImageLoaded base va.mem := memA.symm ▸ prologue_image_after 6 (by decide) la separateA
  have imageB : ImageLoaded base vb.mem := memB.symm ▸ prologue_image_after 6 (by decide) lb separateB
  have checkedA := find_entry_from_prologue a va vapc spA (statusA.trans ra.symm) memA a0 a1 a2 entryA apartA (findApartA va vapc) (compareApartA va vapc)
  have checkedB := find_entry_from_prologue b vb vbpc spB (statusB.trans rb.symm) memB b0 b1 b2 entryB apartB (findApartB vb vbpc) (compareApartB vb vbpc)
  exact ⟨head,va,vb,runA,runB,headEq,vapc,vbpc,statusA,statusB,callPub,imageA,imageB,checkedA,checkedB,memA,memB,spA,spB,a28,b28,a19,b19,a20,b20,a21,b21,a22,b22,a0,b0,a1,b1,a2,b2⟩
end Discv5.SessionPut.ARM64
