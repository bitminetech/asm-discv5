import Proofs.Discv5SessionPutARM64EntryFirstReplayLoans
import Proofs.Discv5SessionPutARM64SecondSetupEvents
import Proofs.Discv5SessionPutARM64EntryFirstCopyReplay
import Proofs.Discv5SessionPutARM64SecondSetupPublic
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_second_setup_loans {base stop : Address} {a b : State}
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
      (∃ (va vb ua ub : State) (head mid tail : List Access), trace = head ++ mid ++ tail ∧
        Replay base stop a head va ∧ Replay base stop b head vb ∧
        va.pc = sitePC base (38 : Site) ∧ vb.pc = sitePC base (38 : Site) ∧
        va.readReg64 .x0 = selectedAtEntry a ∧ va.readReg64 .x1 = a.readReg64 .x1 ∧ va.readReg64 .x2 = 32#64 ∧
        Replay base stop va mid ua ∧ Replay base stop vb mid ub ∧
        Replay base stop ua tail ta ∧ Replay base stop ub tail tb ∧
        ImageLoaded base ua.mem ∧
      (∃ (va vb : State) (head0 tail0 : List Access), head = head0 ++ tail0 ∧
        Replay base stop a head0 va ∧ Replay base stop b head0 vb ∧
        head0 = prologueEvents a base ++ argEvents base 0 8 ∧
        va.pc = sitePC base (15 : Site) ∧ vb.pc = sitePC base (15 : Site) ∧
        va.sp = (Discv5.Bucket.ARM64.stack a).base ∧ va.readReg64 .x0 = a.readReg64 .x0 ∧
        va.readReg64 .x1 = a.readReg64 .x1 ∧ va.readReg64 .x2 = a.readReg64 .x2 ∧
        Discv5.SessionFind.ARM64.table (linkedFind va) = Discv5.SessionFind.ARM64.table a ∧
        Discv5.SessionFind.ARM64.Entry (linkedFind va) ∧
        (linkedFind va).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind va) ∧
        ImageLoaded base va.mem ∧ va.status = .Running ∧
      (∃ (ua ub : State) (xa part scan setup : List Access), tail0 = ([observe va (.bl (-236))] ++ xa) ++ part ∧
        part = scan ++ setup ∧
        ImageLoaded base ua.mem ∧ (∃ q, Replay base stop ua part q) ∧
        Discv5.SessionFind.ARM64.Completed (linkedFind va) ua xa ∧
        Discv5.SessionFind.ARM64.Completed (linkedFind vb) ub xa ∧
        (∀ e ∈ xa, Discv5.SessionFind.ARM64.Granted (linkedFind va) e ∧ Discv5.SessionFind.ARM64.Granted (linkedFind vb) e) ∧
        (∀ e ∈ scan, SelectLoan base (ua.mem.read64 (ua.readReg64 (.gpr 28)+8#64)+0x30db0#64) (ua.readReg64 (.gpr 28)+8#64) e) ∧
        (∀ e ∈ scan, SelectLoan base (ub.mem.read64 (ub.readReg64 (.gpr 28)+8#64)+0x30db0#64) (ub.readReg64 (.gpr 28)+8#64) e) ∧
        (∀ e ∈ scan, ∀ addr width, e.read = some (addr,width) → ua.mem.canRead addr width = true ∧ ub.mem.canRead addr width = true) ∧
        scan.length ≤ 2059 ∧
        setup = [⟨sitePC base (35 : Site),none,none⟩,⟨sitePC base (36 : Site),none,none⟩,⟨sitePC base (37 : Site),none,none⟩]) ∧
        True) ∧
      (∃ ca cb : List Discv5.Copy.ARM64.Observation,
        mid = [observe va (.bl (-7112))] ++ ca.map copyAccess ∧
        mid = [observe vb (.bl (-7112))] ++ cb.map copyAccess ∧
        (∀ e ∈ ca.map copyAccess, CopyLoanGranted ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7112#64))) e) ∧
        (∀ e ∈ cb.map copyAccess, CopyLoanGranted ((vb.writeReg64 .lr (vb.pc+4#64)).setPC (vb.pc+(-7112#64))) e) ∧
        Discv5.Copy.ARM64.Entry ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7112#64))) ∧
        Discv5.Copy.ARM64.Completed ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7112#64))) ua ca ∧ ImageLoaded base va.mem ∧ va.status = .Running) ∧
        tail = [⟨sitePC base (39 : Site),none,none⟩,⟨sitePC base (40 : Site),none,none⟩,⟨sitePC base (41 : Site),none,none⟩]) ∧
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
  obtain ⟨head,va,vb,mid,ua,ub,runA,runB,copyA,copyB,firstpcA,firstpcB,sizeA,findLoans,copyLoans,imageA,imageB,same,apc,bpc,alive,blive,dstA,dstB,srcA,srcB,stackA,stackB,origA,origB,prologueFrameA,prologueFrameB,slotA,slotB,sourceA,sourceB,k21a,k21b,k22a,k22b,k28a,k28b,eq23,eq20,eq21,eq22,eq28,frameA,frameB,permsA,permsB,keptA,keptB⟩ :=
    entry_public_first_copy_replayed_loans la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB entryA entryB findApartA findApartB compareApartA compareApartB outside findStopA findStopB findSepA findSepB selectStops firstA firstB framePolicyA framePolicyB pub copyOutside copyStopA copyStopB
  have imageUA : ImageLoaded base ua.mem := copied_image imageA frameA permsA putApartA
  have imageUB : ImageLoaded base ub.mem := copied_image imageB frameB permsB putApartB
  obtain ⟨tail,ta,tb,prepA,prepB,tailEq,tapc,tbpc,ax0,bx0,ax1,bx1,ax2,bx2,amem,bmem,asp,bsp,aliveA,aliveB,savedRegs,pub2,r23,r21,r22,r28⟩ :=
    after_first_copy_prepare_public_events apc bpc alive blive keptA keptB same eq23 eq20 eq21 eq22 eq28 imageUA imageUB setupStops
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
  exact ⟨head++mid++tail,ta,tb,(runA.append copyA).append prepA,(runB.append copyB).append prepB,⟨va,vb,ua,ub,head,mid,tail,rfl,runA,runB,firstpcA,firstpcB,dstA,srcA,sizeA,copyA,copyB,prepA,prepB,imageUA,findLoans,copyLoans,tailEq⟩,tapc,tbpc,amem.symm ▸ imageUA,bmem.symm ▸ imageUB,aliveA,aliveB,ax0.trans (congrArg (fun x => x+32#64) slotVA),bx0.trans (congrArg (fun x => x+32#64) slotVB),ax1.trans sourceA,bx1.trans sourceB,ax2,bx2,asp.trans stackA,bsp.trans stackB,memA,memB,pmemA,pmemB,(savedRegs 21 (by simp)).1.trans k21a,(savedRegs 21 (by simp)).2.trans k21b,(savedRegs 22 (by simp)).1.trans k22a,(savedRegs 22 (by simp)).2.trans k22b,(savedRegs 23 (by simp)).1.trans slotVA,(savedRegs 23 (by simp)).2.trans slotVB,(savedRegs 28 (by simp)).1.trans k28a,(savedRegs 28 (by simp)).2.trans k28b,pub2,r23,r21,r22,r28⟩
end Discv5.SessionPut.ARM64
