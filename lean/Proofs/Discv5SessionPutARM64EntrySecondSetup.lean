import Proofs.Discv5SessionPutARM64EntryFirstCopyReplay
import Proofs.Discv5SessionPutARM64SecondSetupPublic
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_second_setup {base stop : Address} {a b : State}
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
    (outside : sitePC base (15 : Site) ≠ stop)
    (findStopA : ∀ v, v.pc = sitePC base (15 : Site) → ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind v) stop)
    (findStopB : ∀ v, v.pc = sitePC base (15 : Site) → ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind v) stop)
    (findSepA : ∀ v, v.pc = sitePC base (15 : Site) → v.sp = (Discv5.Bucket.ARM64.stack a).base → ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack (linkedFind v)).Contains (sitePC base i+BitVec.ofNat 64 j))
    (findSepB : ∀ v, v.pc = sitePC base (15 : Site) → v.sp = (Discv5.Bucket.ARM64.stack b).base → ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack (linkedFind v)).Contains (sitePC base i+BitVec.ofNat 64 j))
    (selectStops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop)
    (firstA : Discv5.Copy.ARM64.Entry (firstCopyProxy base a)) (firstB : Discv5.Copy.ARM64.Entry (firstCopyProxy base b))
    (framePolicyA : CopyFramePolicy (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (selectedAtEntry a) (a.readReg64 .x1)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x))
    (framePolicyB : CopyFramePolicy (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (selectedAtEntry b) (b.readReg64 .x1)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x))
    (pub : EntryPublicEq base a b)
    (copyOutside : sitePC base (38 : Site) ≠ stop)
    (copyStopA : ∀ (v : State), v.pc = sitePC base (38 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7112#64))).pc 48 stop)
    (copyStopB : ∀ (v : State), v.pc = sitePC base (38 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7112#64))).pc 48 stop)
    (putApartA : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 (sitePC base i+BitVec.ofNat 64 j))
    (putApartB : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 (sitePC base i+BitVec.ofNat 64 j))
    (setupStops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (42 : Site) ∧ tb.pc = sitePC base (42 : Site) ∧
      ImageLoaded base ta.mem ∧ ImageLoaded base tb.mem ∧ ta.status = .Running ∧ tb.status = .Running ∧
      ta.readReg64 .x0 = selectedAtEntry a+32#64 ∧ tb.readReg64 .x0 = selectedAtEntry b+32#64 ∧
      ta.readReg64 .x1 = a.readReg64 .x2 ∧ tb.readReg64 .x1 = b.readReg64 .x2 ∧ ta.readReg64 .x2 = 32#64 ∧ tb.readReg64 .x2 = 32#64 ∧
      ta.sp = (Discv5.Bucket.ARM64.stack a).base ∧ tb.sp = (Discv5.Bucket.ARM64.stack b).base ∧
      (∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x → ta.mem.cells x = a.mem.cells x) ∧
      (∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x → tb.mem.cells x = b.mem.cells x) ∧
      (∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x → ta.mem.cells x = (a.mem.writeBytes (Discv5.Bucket.ARM64.stack a).base (Discv5.Bucket.ARM64.savedBytes a 6)).cells x) ∧
      (∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x → tb.mem.cells x = (b.mem.writeBytes (Discv5.Bucket.ARM64.stack b).base (Discv5.Bucket.ARM64.savedBytes b 6)).cells x) ∧
      ta.readReg64 (.gpr 21) = a.readReg64 .x3 ∧ tb.readReg64 (.gpr 21) = b.readReg64 .x3 ∧
      ta.readReg64 (.gpr 22) = a.readReg64 .x4 ∧ tb.readReg64 (.gpr 22) = b.readReg64 .x4 ∧
      ta.readReg64 (.gpr 23) = selectedAtEntry a ∧ tb.readReg64 (.gpr 23) = selectedAtEntry b ∧
      ta.readReg64 (.gpr 28) = a.readReg64 .x0 ∧ tb.readReg64 (.gpr 28) = b.readReg64 .x0 ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧ ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧
      ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22) ∧ ta.readReg64 (.gpr 28) = tb.readReg64 (.gpr 28) := by
  obtain ⟨head,va,vb,mid,ua,ub,runA,runB,copyA,copyB,imageA,imageB,same,apc,bpc,alive,blive,dstA,dstB,srcA,srcB,stackA,stackB,origA,origB,prologueFrameA,prologueFrameB,slotA,slotB,sourceA,sourceB,k21a,k21b,k22a,k22b,k28a,k28b,eq23,eq20,eq21,eq22,eq28,frameA,frameB,permsA,permsB,keptA,keptB⟩ :=
    entry_public_first_copy_replayed la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB entryA entryB findApartA findApartB compareApartA compareApartB outside findStopA findStopB findSepA findSepB selectStops firstA firstB framePolicyA framePolicyB pub copyOutside copyStopA copyStopB
  have imageUA : ImageLoaded base ua.mem := copied_image imageA frameA permsA putApartA
  have imageUB : ImageLoaded base ub.mem := copied_image imageB frameB permsB putApartB
  obtain ⟨tail,ta,tb,prepA,prepB,tapc,tbpc,ax0,bx0,ax1,bx1,ax2,bx2,amem,bmem,asp,bsp,aliveA,aliveB,savedRegs,pub2,r23,r21,r22,r28⟩ :=
    after_first_copy_prepare_public apc bpc alive blive keptA keptB same eq23 eq20 eq21 eq22 eq28 imageUA imageUB setupStops
  have slotVA : va.readReg64 (.gpr 23) = selectedAtEntry a := slotA.symm.trans dstA
  have slotVB : vb.readReg64 (.gpr 23) = selectedAtEntry b := slotB.symm.trans dstB
  have memA : ∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x → ta.mem.cells x = a.mem.cells x := by
    intro x hs hf hd; rw [amem,frameA x hd,origA x hs hf]
  have memB : ∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x → tb.mem.cells x = b.mem.cells x := by
    intro x hs hf hd; rw [bmem,frameB x hd,origB x hs hf]
  have pmemA : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x → ta.mem.cells x = (a.mem.writeBytes (Discv5.Bucket.ARM64.stack a).base (Discv5.Bucket.ARM64.savedBytes a 6)).cells x := by
    intro x hf hd; rw [amem,frameA x hd,prologueFrameA x hf]
  have pmemB : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x → tb.mem.cells x = (b.mem.writeBytes (Discv5.Bucket.ARM64.stack b).base (Discv5.Bucket.ARM64.savedBytes b 6)).cells x := by
    intro x hf hd; rw [bmem,frameB x hd,prologueFrameB x hf]
  exact ⟨head++mid++tail,ta,tb,(runA.append copyA).append prepA,(runB.append copyB).append prepB,tapc,tbpc,amem.symm ▸ imageUA,bmem.symm ▸ imageUB,aliveA,aliveB,ax0.trans (congrArg (fun x => x+32#64) slotVA),bx0.trans (congrArg (fun x => x+32#64) slotVB),ax1.trans sourceA,bx1.trans sourceB,ax2,bx2,asp.trans stackA,bsp.trans stackB,memA,memB,pmemA,pmemB,(savedRegs 21 (by simp)).1.trans k21a,(savedRegs 21 (by simp)).2.trans k21b,(savedRegs 22 (by simp)).1.trans k22a,(savedRegs 22 (by simp)).2.trans k22b,(savedRegs 23 (by simp)).1.trans slotVA,(savedRegs 23 (by simp)).2.trans slotVB,(savedRegs 28 (by simp)).1.trans k28a,(savedRegs 28 (by simp)).2.trans k28b,pub2,r23,r21,r22,r28⟩
end Discv5.SessionPut.ARM64
