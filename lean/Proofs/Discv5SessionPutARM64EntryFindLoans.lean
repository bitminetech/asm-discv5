import Proofs.Discv5SessionPutARM64CopyView
import Proofs.Discv5SessionPutARM64EntryPublicChecked
import Proofs.Discv5SessionPutARM64FindSelectLoans
import Proofs.Discv5SessionPutARM64SelectionInputs
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_first_copy_loans {base stop : Address} {a b : State}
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
    (pub : EntryPublicEq base a b) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      (∃ (va vb : State) (head tail : List Access), trace = head ++ tail ∧
        Replay base stop a head va ∧ Replay base stop b head vb ∧
        head = prologueEvents a base ++ argEvents base 0 8 ∧
        va.pc = sitePC base (15 : Site) ∧ vb.pc = sitePC base (15 : Site) ∧
        va.sp = (Discv5.Bucket.ARM64.stack a).base ∧ va.readReg64 .x0 = a.readReg64 .x0 ∧
        va.readReg64 .x1 = a.readReg64 .x1 ∧ va.readReg64 .x2 = a.readReg64 .x2 ∧
        Discv5.SessionFind.ARM64.table (linkedFind va) = Discv5.SessionFind.ARM64.table a ∧
        Discv5.SessionFind.ARM64.Entry (linkedFind va) ∧
        (linkedFind va).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind va) ∧
        ImageLoaded base va.mem ∧ va.status = .Running ∧
      (∃ (ua ub : State) (xa part scan setup : List Access), tail = ([observe va (.bl (-236))] ++ xa) ++ part ∧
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
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      ImageLoaded base ta.mem ∧ ImageLoaded base tb.mem ∧ ta.status = .Running ∧ tb.status = .Running ∧
      ta.readReg64 .x0 = selectedAtEntry a ∧ tb.readReg64 .x0 = selectedAtEntry b ∧
      ta.readReg64 .x1 = a.readReg64 .x1 ∧ tb.readReg64 .x1 = b.readReg64 .x1 ∧
      ta.readReg64 .x2 = 32#64 ∧ tb.readReg64 .x2 = 32#64 ∧
      ta.sp = (Discv5.Bucket.ARM64.stack a).base ∧ tb.sp = (Discv5.Bucket.ARM64.stack b).base ∧
      (∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ta.mem.cells x = a.mem.cells x) ∧
      (∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → tb.mem.cells x = b.mem.cells x) ∧
      (∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ta.mem.cells x = (a.mem.writeBytes (Discv5.Bucket.ARM64.stack a).base (Discv5.Bucket.ARM64.savedBytes a 6)).cells x) ∧
      (∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → tb.mem.cells x = (b.mem.writeBytes (Discv5.Bucket.ARM64.stack b).base (Discv5.Bucket.ARM64.savedBytes b 6)).cells x) ∧
      ta.readReg64 .x0 = ta.readReg64 (.gpr 23) ∧ tb.readReg64 .x0 = tb.readReg64 (.gpr 23) ∧
      ta.readReg64 (.gpr 20) = a.readReg64 .x2 ∧ tb.readReg64 (.gpr 20) = b.readReg64 .x2 ∧
      ta.readReg64 (.gpr 21) = a.readReg64 .x3 ∧ tb.readReg64 (.gpr 21) = b.readReg64 .x3 ∧
      ta.readReg64 (.gpr 22) = a.readReg64 .x4 ∧ tb.readReg64 (.gpr 22) = b.readReg64 .x4 ∧
      ta.readReg64 (.gpr 28) = a.readReg64 .x0 ∧ tb.readReg64 (.gpr 28) = b.readReg64 .x0 ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧ ta.readReg64 (.gpr 20) = tb.readReg64 (.gpr 20) ∧
      ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧ ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22) ∧ ta.readReg64 (.gpr 28) = tb.readReg64 (.gpr 28) ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64)))
        ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) := by
  obtain ⟨head,va,vb,runA,runB,headEq,vapc,vbpc,statusA,statusB,callPub,imageA,imageB,checkedA,checkedB,memA,memB,spA,spB,a28,b28,a19,b19,a20,b20,a21,b21,a22,b22,a0,b0,a1,b1,a2,b2⟩ :=
    entry_public_reaches_checked_find la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB entryA entryB findApartA findApartB compareApartA compareApartB pub
  have ctxA : (linkedFind va).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind va) := by
    change va.readReg64 (.gpr 28)+8#64 = va.readReg64 .x0+8#64
    rw [a28,a0]
  have ctxB : (linkedFind vb).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind vb) := by
    change vb.readReg64 (.gpr 28)+8#64 = vb.readReg64 .x0+8#64
    rw [b28,b0]
  have word : (linkedFind va).mem.read64 (Discv5.SessionFind.ARM64.context (linkedFind va)) =
      (linkedFind vb).mem.read64 (Discv5.SessionFind.ARM64.context (linkedFind vb)) := by
    have table := callPub.lookup.tableAddress
    simp only [Discv5.SessionFind.ARM64.table] at table
    bv_omega
  obtain ⟨tail,ta,tb,tailA,tailB,loans,tapc,tbpc,l1a,l1b,r1a,r1b,eq23,eq20,eq21,eq22,eq28,publicEq,chosenA,chosenB,srcA,srcB,slotA,slotB,sourceA,sourceB,k21a,k21b,k22a,k22b,k28a,k28b,sizeA,sizeB,stackA,stackB,frameA,frameB⟩ :=
    find_select_copy_public_loans imageA imageB statusA statusB vapc vbpc outside checkedA checkedB
      (raw_find_public_eq callPub.lookup) (findStopA va vapc) (findStopB vb vbpc) ctxA ctxB
      (findSepA va vapc spA) (findSepB vb vbpc spB) selectStops word callPub.lookup.markers callPub.sp callPub.registers
  have selA := selection_from_prologue a va memA a0 a1 a2 apartA
  have selB := selection_from_prologue b vb memB b0 b1 b2 apartB
  have tabA := table_from_prologue a va memA a0 (fun i hi => apartA _ (Or.inl ⟨i,hi,rfl⟩))
  have tabB := table_from_prologue b vb memB b0 (fun i hi => apartB _ (Or.inl ⟨i,hi,rfl⟩))
  dsimp only at selA selB tabA tabB
  simp only [linkedFind] at chosenA chosenB
  have dstA : ta.readReg64 .x0 = selectedAtEntry a := by
    rw [tabA,selA] at chosenA
    exact chosenA
  have dstB : tb.readReg64 .x0 = selectedAtEntry b := by
    rw [tabB,selB] at chosenB
    exact chosenB
  have copyFrameA : ∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ta.mem.cells x = a.mem.cells x := by
    intro x out lookup
    have h := frameA x (by simpa [linkedFind,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,spA] using lookup)
    rw [h,memA]
    apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using out
  have copyFrameB : ∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → tb.mem.cells x = b.mem.cells x := by
    intro x out lookup
    have h := frameB x (by simpa [linkedFind,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,spB] using lookup)
    rw [h,memB]
    apply Discv5.Copy.ARM64.writeBytes_outside
    simpa [Discv5.Bucket.ARM64.saved_length] using out
  have prologueFrameA : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ta.mem.cells x = (a.mem.writeBytes (Discv5.Bucket.ARM64.stack a).base (Discv5.Bucket.ARM64.savedBytes a 6)).cells x := by
    intro x h; rw [←memA]; exact frameA x (by simpa [linkedFind,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,spA] using h)
  have prologueFrameB : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → tb.mem.cells x = (b.mem.writeBytes (Discv5.Bucket.ARM64.stack b).base (Discv5.Bucket.ARM64.savedBytes b 6)).cells x := by
    intro x h; rw [←memB]; exact frameB x (by simpa [linkedFind,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,spB] using h)
  exact ⟨head++tail,ta,tb,runA.append tailA,runB.append tailB,⟨va,vb,head,tail,rfl,runA,runB,headEq,vapc,vbpc,spA,a0,a1,a2,tabA,checkedA,ctxA,imageA,statusA,loans,True.intro⟩,tapc,tbpc,l1a,l1b,r1a,r1b,dstA,dstB,srcA.trans a19,srcB.trans b19,sizeA,sizeB,stackA.trans spA,stackB.trans spB,copyFrameA,copyFrameB,prologueFrameA,prologueFrameB,slotA,slotB,sourceA.trans a20,sourceB.trans b20,k21a.trans a21,k21b.trans b21,k22a.trans a22,k22b.trans b22,k28a.trans a28,k28b.trans b28,eq23,eq20,eq21,eq22,eq28,publicEq⟩
end Discv5.SessionPut.ARM64
