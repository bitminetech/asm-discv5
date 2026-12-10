import Proofs.Discv5SessionPutARM64EntryCheckedLoans
import Proofs.Discv5SessionPutARM64CopyTraceLoans
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_first_copy_replayed_loans {base stop : Address} {a b : State}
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
    (copyStopB : ∀ (v : State), v.pc = sitePC base (38 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7112#64))).pc 48 stop) :
    ∃ trace ta tb tail ua ub, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      Replay base stop ta tail ua ∧ Replay base stop tb tail ub ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      ta.readReg64 .x2 = 32#64 ∧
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
      (∃ ca cb : List Discv5.Copy.ARM64.Observation,
        tail = [observe ta (.bl (-7112))] ++ ca.map copyAccess ∧
        tail = [observe tb (.bl (-7112))] ++ cb.map copyAccess ∧
        (∀ e ∈ ca.map copyAccess, CopyLoanGranted ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) e) ∧
        (∀ e ∈ cb.map copyAccess, CopyLoanGranted ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) e) ∧
        Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) ∧
        Discv5.Copy.ARM64.Completed ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) ua ca ∧ ImageLoaded base ta.mem ∧ ta.status = .Running) ∧
      ImageLoaded base ta.mem ∧ ImageLoaded base tb.mem ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) ∧
      ua.pc = sitePC base (39 : Site) ∧ ub.pc = sitePC base (39 : Site) ∧ ua.status = .Running ∧ ub.status = .Running ∧
      ta.readReg64 .x0 = selectedAtEntry a ∧ tb.readReg64 .x0 = selectedAtEntry b ∧
      ta.readReg64 .x1 = a.readReg64 .x1 ∧ tb.readReg64 .x1 = b.readReg64 .x1 ∧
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
      (∀ x, ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x → ua.mem.cells x = ta.mem.cells x) ∧
      (∀ x, ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x → ub.mem.cells x = tb.mem.cells x) ∧
      (∀ x, ua.mem.perm x = ta.mem.perm x) ∧ (∀ x, ub.mem.perm x = tb.mem.perm x) ∧
      Discv5.Copy.ARM64.kept ua = Discv5.Copy.ARM64.kept ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) ∧
      Discv5.Copy.ARM64.kept ub = Discv5.Copy.ARM64.kept ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) := by
  obtain ⟨trace,ta,tb,runA,runB,findLoans,tapc,tbpc,l1a,l1b,r1a,r1b,dstA,dstB,srcA,srcB,sizeA,sizeB,stackA,stackB,frameA,frameB,prologueFrameA,prologueFrameB,slotA,slotB,sourceA,sourceB,k21a,k21b,k22a,k22b,k28a,k28b,eq23,eq20,eq21,eq22,eq28,checkedA,checkedB,publicEq⟩ :=
    entry_public_first_copy_checked_loans la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB entryA entryB findApartA findApartB compareApartA compareApartB outside findStopA findStopB findSepA findSepB selectStops firstA firstB framePolicyA framePolicyB pub
  obtain ⟨tail,ua,ub,ca,cb,copyA,copyB,eqA,eqB,grantsA,grantsB,copyEntryA,copyDoneA,uapc,ubpc,uar,ubr,keptA,keptB,cframeA,cframeB,permsA,permsB⟩ :=
    first_copy_public_trace_state_loans l1a l1b r1a r1b tapc tbpc copyOutside checkedA checkedB publicEq (copyStopA ta tapc) (copyStopB tb tbpc)
  have da : Discv5.Copy.ARM64.destination ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) = selectedAtEntry a := by
    simpa [Discv5.Copy.ARM64.destination,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using dstA
  have db : Discv5.Copy.ARM64.destination ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) = selectedAtEntry b := by
    simpa [Discv5.Copy.ARM64.destination,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using dstB
  have sa : Discv5.Copy.ARM64.size ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) = 32 := by
    simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat sizeA
  have sb : Discv5.Copy.ARM64.size ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) = 32 := by
    simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat sizeB
  rw [da,sa] at cframeA
  rw [db,sb] at cframeB
  exact ⟨trace,ta,tb,tail,ua,ub,runA,runB,copyA,copyB,tapc,tbpc,sizeA,findLoans,⟨ca,cb,eqA,eqB,grantsA,grantsB,copyEntryA,copyDoneA,l1a,r1a⟩,l1a,l1b,publicEq,uapc,ubpc,uar,ubr,dstA,dstB,srcA,srcB,stackA,stackB,frameA,frameB,prologueFrameA,prologueFrameB,slotA,slotB,sourceA,sourceB,k21a,k21b,k22a,k22b,k28a,k28b,eq23,eq20,eq21,eq22,eq28,cframeA,cframeB,permsA,permsB,keptA,keptB⟩
end Discv5.SessionPut.ARM64
