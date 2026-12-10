import Proofs.Discv5SessionPutARM64EntryFindLoans

import Proofs.Discv5SessionPutARM64FirstCopyEntryFacts
import Proofs.Discv5SessionPutARM64EntryPublicChecked
import Proofs.Discv5SessionPutARM64FindSelectPublicFacts
import Proofs.Discv5SessionPutARM64SelectionInputs
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_first_copy_checked_loans {base stop : Address} {a b : State}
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
      Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) ∧
      Discv5.Copy.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64)))
        ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) := by
  obtain ⟨trace,ta,tb,runA,runB,loans,tapc,tbpc,l1a,l1b,r1a,r1b,dstA,dstB,srcA,srcB,sizeA,sizeB,stackA,stackB,frameA,frameB,prologueFrameA,prologueFrameB,slotA,slotB,sourceA,sourceB,k21a,k21b,k22a,k22b,k28a,k28b,eq23,eq20,eq21,eq22,eq28,publicEq⟩ :=
    entry_public_first_copy_loans la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB entryA entryB findApartA findApartB compareApartA compareApartB outside findStopA findStopB findSepA findSepB selectStops pub
  have checkedA := first_copy_entry_from_facts a ta firstA tapc stackA r1a ra dstA srcA sizeA frameA framePolicyA
  have checkedB := first_copy_entry_from_facts b tb firstB tbpc stackB r1b rb dstB srcB sizeB frameB framePolicyB
  exact ⟨trace,ta,tb,runA,runB,loans,tapc,tbpc,l1a,l1b,r1a,r1b,dstA,dstB,srcA,srcB,sizeA,sizeB,stackA,stackB,frameA,frameB,prologueFrameA,prologueFrameB,slotA,slotB,sourceA,sourceB,k21a,k21b,k22a,k22b,k28a,k28b,eq23,eq20,eq21,eq22,eq28,checkedA,checkedB,publicEq⟩
end Discv5.SessionPut.ARM64
