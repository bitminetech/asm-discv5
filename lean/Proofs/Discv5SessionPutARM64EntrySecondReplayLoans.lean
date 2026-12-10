import Proofs.Discv5SessionPutARM64EntrySecondCheckedLoans
import Proofs.Discv5SessionPutARM64CopyTraceLoans
import Proofs.Discv5SessionPutARM64EntryBothCopiesReturn
import Proofs.Discv5SessionPutARM64CopyTraceFrame
import Proofs.Discv5SessionPutARM64SlotFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_second_copy_replayed_loans {base stop : Address} {a b : State}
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
    (setupStops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop)
    (secondA : Discv5.Copy.ARM64.Entry (secondCopyProxy base a)) (secondB : Discv5.Copy.ARM64.Entry (secondCopyProxy base b))
    (secondPolicyA : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (selectedAtEntry a+32#64) (a.readReg64 .x2)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x))
    (secondPolicyB : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (selectedAtEntry b+32#64) (b.readReg64 .x2)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x))
    (outside2 : sitePC base (42 : Site) ≠ stop)
    (copyStop2A : ∀ (v : State), v.pc = sitePC base (42 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7128#64))).pc 48 stop)
    (copyStop2B : ∀ (v : State), v.pc = sitePC base (42 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7128#64))).pc 48 stop) :
    ∃ trace ta tb tail ua ub, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      Replay base stop ta tail ua ∧ Replay base stop tb tail ub ∧
      ta.pc = sitePC base (42 : Site) ∧ tb.pc = sitePC base (42 : Site) ∧
        ta.readReg64 .x0 = selectedAtEntry a+32#64 ∧ ta.readReg64 .x1 = a.readReg64 .x2 ∧ ta.readReg64 .x2 = 32#64 ∧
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
      (∃ ca cb : List Discv5.Copy.ARM64.Observation,
        tail = [observe ta (.bl (-7128))] ++ ca.map copyAccess ∧
        tail = [observe tb (.bl (-7128))] ++ cb.map copyAccess ∧
        (∀ e ∈ ca.map copyAccess, CopyLoanGranted ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) e) ∧
        (∀ e ∈ cb.map copyAccess, CopyLoanGranted ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) e) ∧
        Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) ∧
        Discv5.Copy.ARM64.Completed ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) ua ca ∧ ImageLoaded base ta.mem ∧ ta.status = .Running) ∧
      ua.pc = sitePC base (43 : Site) ∧ ub.pc = sitePC base (43 : Site) ∧ ua.status = .Running ∧ ub.status = .Running ∧
      ua.readReg64 (.gpr 21) = a.readReg64 .x3 ∧ ub.readReg64 (.gpr 21) = b.readReg64 .x3 ∧
      ua.readReg64 (.gpr 22) = a.readReg64 .x4 ∧ ub.readReg64 (.gpr 22) = b.readReg64 .x4 ∧
      ua.readReg64 (.gpr 23) = selectedAtEntry a ∧ ub.readReg64 (.gpr 23) = selectedAtEntry b ∧
      ua.readReg64 (.gpr 28) = a.readReg64 .x0 ∧ ub.readReg64 (.gpr 28) = b.readReg64 .x0 ∧
      ua.sp = (Discv5.Bucket.ARM64.stack a).base ∧ ub.sp = (Discv5.Bucket.ARM64.stack b).base ∧
      ta.sp = (Discv5.Bucket.ARM64.stack a).base ∧ tb.sp = (Discv5.Bucket.ARM64.stack b).base ∧
      (∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a+32#64) 32 x → ua.mem.cells x = a.mem.cells x) ∧
      (∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b+32#64) 32 x → ub.mem.cells x = b.mem.cells x) ∧
      (∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 64 x → ua.mem.cells x = (a.mem.writeBytes (Discv5.Bucket.ARM64.stack a).base (Discv5.Bucket.ARM64.savedBytes a 6)).cells x) ∧
      (∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 64 x → ub.mem.cells x = (b.mem.writeBytes (Discv5.Bucket.ARM64.stack b).base (Discv5.Bucket.ARM64.savedBytes b 6)).cells x) ∧
      Discv5.Copy.ARM64.kept ua = Discv5.Copy.ARM64.kept ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) ∧
      Discv5.Copy.ARM64.kept ub = Discv5.Copy.ARM64.kept ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧ ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧ ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22) ∧ ta.readReg64 (.gpr 28) = tb.readReg64 (.gpr 28) ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) := by
  obtain ⟨head,ta,tb,runA,runB,loans,tapc,tbpc,imageA,imageB,aliveA,aliveB,dstA,dstB,srcA,srcB,sizeA,sizeB,stackA,stackB,frameA,frameB,prologueFrameA,prologueFrameB,k21a,k21b,k22a,k22b,k23a,k23b,k28a,k28b,checkedA,checkedB,same,eq23,eq21,eq22,eq28⟩ :=
    entry_public_second_copy_checked_loans la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB entryA entryB findApartA findApartB compareApartA compareApartB outside findStopA findStopB findSepA findSepB selectStops firstA firstB framePolicyA framePolicyB pub copyOutside copyStopA copyStopB putApartA putApartB setupStops secondA secondB secondPolicyA secondPolicyB
  obtain ⟨tail,ua,ub,ca,cb,copyA,copyB,eqA,eqB,grantsA,grantsB,copyEntryA,copyDoneA,uapc,ubpc,uar,ubr,keptA,keptB,cframeA,cframeB,permsA,permsB⟩ :=
    second_copy_public_trace_state_loans imageA imageB aliveA aliveB tapc tbpc outside2 checkedA checkedB same (copyStop2A ta tapc) (copyStop2B tb tbpc)
  have da : Discv5.Copy.ARM64.destination ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) = selectedAtEntry a+32#64 := by
    simpa [Discv5.Copy.ARM64.destination,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using dstA
  have db : Discv5.Copy.ARM64.destination ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) = selectedAtEntry b+32#64 := by
    simpa [Discv5.Copy.ARM64.destination,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using dstB
  have sa : Discv5.Copy.ARM64.size ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) = 32 := by
    simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat sizeA
  have sb : Discv5.Copy.ARM64.size ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) = 32 := by
    simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat sizeB
  rw [da,sa] at cframeA
  rw [db,sb] at cframeB
  have mA : ∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a+32#64) 32 x → ua.mem.cells x = a.mem.cells x := by
    intro x hs hf h1 h2; rw [cframeA x h2,frameA x hs hf h1]
  have mB : ∀ x, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x → ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b+32#64) 32 x → ub.mem.cells x = b.mem.cells x := by
    intro x hs hf h1 h2; rw [cframeB x h2,frameB x hs hf h1]
  have pmA : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 64 x → ua.mem.cells x = (a.mem.writeBytes (Discv5.Bucket.ARM64.stack a).base (Discv5.Bucket.ARM64.savedBytes a 6)).cells x := by
    intro x hf hd
    obtain ⟨d1,d2⟩ := outside_slot_copies (selectedAtEntry a) x hd
    rw [cframeA x d2,prologueFrameA x hf d1]
  have pmB : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 64 x → ub.mem.cells x = (b.mem.writeBytes (Discv5.Bucket.ARM64.stack b).base (Discv5.Bucket.ARM64.savedBytes b 6)).cells x := by
    intro x hf hd
    obtain ⟨d1,d2⟩ := outside_slot_copies (selectedAtEntry b) x hd
    rw [cframeB x d2,prologueFrameB x hf d1]
  have keepA (r : BitVec 5) (h : r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28) : ua.readReg64 (.gpr r) = ta.readReg64 (.gpr r) := by
    have nz : r ≠ 0#5 := by rcases h with h|h|h|h <;> simp [h]
    have no : r ≠ 1#5 := by rcases h with h|h|h|h <;> simp [h]
    have nt : r ≠ 2#5 := by rcases h with h|h|h|h <;> simp [h]
    have nth : r ≠ 3#5 := by rcases h with h|h|h|h <;> simp [h]
    have nlr : r ≠ 30#5 := by rcases h with h|h|h|h <;> simp [h]
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,nz,no,nt,nth,nlr] using copy_kept_reg keptA r nz no nt nth
  have keepB (r : BitVec 5) (h : r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28) : ub.readReg64 (.gpr r) = tb.readReg64 (.gpr r) := by
    have nz : r ≠ 0#5 := by rcases h with h|h|h|h <;> simp [h]
    have no : r ≠ 1#5 := by rcases h with h|h|h|h <;> simp [h]
    have nt : r ≠ 2#5 := by rcases h with h|h|h|h <;> simp [h]
    have nth : r ≠ 3#5 := by rcases h with h|h|h|h <;> simp [h]
    have nlr : r ≠ 30#5 := by rcases h with h|h|h|h <;> simp [h]
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,nz,no,nt,nth,nlr] using copy_kept_reg keptB r nz no nt nth
  have asp : ua.sp = ta.sp := by simpa [Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64] using congrArg State.sp keptA
  have bsp : ub.sp = tb.sp := by simpa [Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64] using congrArg State.sp keptB
  exact ⟨head,ta,tb,tail,ua,ub,runA,runB,copyA,copyB,tapc,tbpc,dstA,srcA,sizeA,loans,⟨ca,cb,eqA,eqB,grantsA,grantsB,copyEntryA,copyDoneA,imageA,aliveA⟩,uapc,ubpc,uar,ubr,(keepA 21 (by simp)).trans k21a,(keepB 21 (by simp)).trans k21b,(keepA 22 (by simp)).trans k22a,(keepB 22 (by simp)).trans k22b,(keepA 23 (by simp)).trans k23a,(keepB 23 (by simp)).trans k23b,(keepA 28 (by simp)).trans k28a,(keepB 28 (by simp)).trans k28b,asp.trans stackA,bsp.trans stackB,stackA,stackB,mA,mB,pmA,pmB,keptA,keptB,eq23,eq21,eq22,eq28,same⟩
end Discv5.SessionPut.ARM64
