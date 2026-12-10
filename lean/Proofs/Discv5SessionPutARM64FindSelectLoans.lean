import Proofs.Discv5SessionPutARM64FindSelectTrace
import Proofs.Discv5SessionPutARM64FirstSetupLoans
import Proofs.Discv5SessionPutARM64FindLoans
import Proofs.Discv5SessionPutARM64SelectedTraceFacts
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 4096
theorem find_select_copy_public_loans {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (15 : Site)) (pb : b.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry (linkedFind a)) (eb : Discv5.SessionFind.ARM64.Entry (linkedFind b))
    (same : FindPublicEq (linkedFind a) (linkedFind b))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind a) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind b) stop)
    (ctxA : (linkedFind a).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind a))
    (ctxB : (linkedFind b).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind b))
    (sepA : ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack (linkedFind a)).Contains (sitePC base i + BitVec.ofNat 64 j))
    (sepB : ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack (linkedFind b)).Contains (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop)
    (sameWord : (linkedFind a).mem.read64 (Discv5.SessionFind.ARM64.context (linkedFind a)) =
      (linkedFind b).mem.read64 (Discv5.SessionFind.ARM64.context (linkedFind b)))
    (sameMarkers : ∀ j < 256, (Discv5.SessionFind.ARM64.slotData (linkedFind a) j).marker =
      (Discv5.SessionFind.ARM64.slotData (linkedFind b) j).marker)
    (sameSP : a.sp = b.sp)
    (sameRegs : ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 28) → a.readReg64 (.gpr r) = b.readReg64 (.gpr r)) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      (∃ (ua ub : State) (xa tail scan setup : List Access), trace = ([observe a (.bl (-236))] ++ xa) ++ tail ∧
        tail = scan ++ setup ∧
        ImageLoaded base ua.mem ∧ (∃ q, Replay base stop ua tail q) ∧
        Discv5.SessionFind.ARM64.Completed (linkedFind a) ua xa ∧
        Discv5.SessionFind.ARM64.Completed (linkedFind b) ub xa ∧
        (∀ e ∈ xa, Discv5.SessionFind.ARM64.Granted (linkedFind a) e ∧ Discv5.SessionFind.ARM64.Granted (linkedFind b) e) ∧
        (∀ e ∈ scan, SelectLoan base (ua.mem.read64 (ua.readReg64 (.gpr 28)+8#64)+0x30db0#64) (ua.readReg64 (.gpr 28)+8#64) e) ∧
        (∀ e ∈ scan, SelectLoan base (ub.mem.read64 (ub.readReg64 (.gpr 28)+8#64)+0x30db0#64) (ub.readReg64 (.gpr 28)+8#64) e) ∧
        (∀ e ∈ scan, ∀ addr width, e.read = some (addr,width) → ua.mem.canRead addr width = true ∧ ub.mem.canRead addr width = true) ∧
        scan.length ≤ 2059 ∧
        setup = [⟨sitePC base (35 : Site),none,none⟩,⟨sitePC base (36 : Site),none,none⟩,⟨sitePC base (37 : Site),none,none⟩]) ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      ImageLoaded base ta.mem ∧ ImageLoaded base tb.mem ∧ ta.status = .Running ∧ tb.status = .Running ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧ ta.readReg64 (.gpr 20) = tb.readReg64 (.gpr 20) ∧
      ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧ ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22) ∧
      ta.readReg64 (.gpr 28) = tb.readReg64 (.gpr 28) ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64)))
        ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) ∧
      ta.readReg64 .x0 = scanSlot (Discv5.SessionFind.ARM64.table (linkedFind a))
        (selected (Discv5.SessionFind.ARM64.slotData (linkedFind a)) (Discv5.SessionFind.ARM64.request (linkedFind a)) (Discv5.SessionFind.ARM64.endpointBytes (linkedFind a))) ∧
      tb.readReg64 .x0 = scanSlot (Discv5.SessionFind.ARM64.table (linkedFind b))
        (selected (Discv5.SessionFind.ARM64.slotData (linkedFind b)) (Discv5.SessionFind.ARM64.request (linkedFind b)) (Discv5.SessionFind.ARM64.endpointBytes (linkedFind b))) ∧
      ta.readReg64 .x1 = a.readReg64 (.gpr 19) ∧ tb.readReg64 .x1 = b.readReg64 (.gpr 19) ∧
      ta.readReg64 .x0 = ta.readReg64 (.gpr 23) ∧ tb.readReg64 .x0 = tb.readReg64 (.gpr 23) ∧
      ta.readReg64 (.gpr 20) = a.readReg64 (.gpr 20) ∧ tb.readReg64 (.gpr 20) = b.readReg64 (.gpr 20) ∧
      ta.readReg64 (.gpr 21) = a.readReg64 (.gpr 21) ∧ tb.readReg64 (.gpr 21) = b.readReg64 (.gpr 21) ∧
      ta.readReg64 (.gpr 22) = a.readReg64 (.gpr 22) ∧ tb.readReg64 (.gpr 22) = b.readReg64 (.gpr 22) ∧
      ta.readReg64 (.gpr 28) = a.readReg64 (.gpr 28) ∧ tb.readReg64 (.gpr 28) = b.readReg64 (.gpr 28) ∧
      ta.readReg64 .x2 = 32#64 ∧ tb.readReg64 .x2 = 32#64 ∧ ta.sp = a.sp ∧ tb.sp = b.sp ∧
      (∀ x, ¬(Discv5.SessionFind.ARM64.stack (linkedFind a)).Contains x → ta.mem.cells x = a.mem.cells x) ∧
      (∀ x, ¬(Discv5.SessionFind.ARM64.stack (linkedFind b)).Contains x → tb.mem.cells x = b.mem.cells x) := by
  obtain ⟨ua,ub,xa,xb,da,db,result,eqTrace,runA,runB,grantA,grantB⟩ :=
    paired_find_replay_loans la lb ra rb pa pb outside ea eb same stopA stopB
  have retA : Discv5.SessionFind.ARM64.returnPC (linkedFind a) = sitePC base (16 : Site) := by
    simp [linkedFind,Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pa,sitePC,BitVec.add_assoc] <;> decide
  have retB : Discv5.SessionFind.ARM64.returnPC (linkedFind b) = sitePC base (16 : Site) := by
    simp [linkedFind,Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pb,sitePC,BitVec.add_assoc] <;> decide
  have imageA : ImageLoaded base (linkedFind a).mem := by simpa [linkedFind,State.setPC,State.writeReg64] using la
  have imageB : ImageLoaded base (linkedFind b).mem := by simpa [linkedFind,State.setPC,State.writeReg64] using lb
  obtain ⟨readyA,readyB,table⟩ := paired_find_select_ready imageA imageB ea eb da db retA retB ctxA ctxB sepA sepB
    (fun i lo hi => stops i lo (by omega)) sameWord sameMarkers
  have frameA := find_completed_caller_regs ea da
  have frameB := find_completed_caller_regs eb db
  have sp : ua.sp = ub.sp := frameA.1.trans (sameSP.trans frameB.1.symm)
  have regs : ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 28) → ua.readReg64 (.gpr r) = ub.readReg64 (.gpr r) := by
    intro r h
    have expanded : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28 := by
      rcases h with h|h|h|h|h <;> simp [h]
    exact (frameA.2 r expanded).trans ((sameRegs r h).trans (frameB.2 r expanded).symm)
  obtain ⟨tail,ta,tb,selectA,selectB,selectionLoans,tapc,tbpc,l1a,l1b,r1a,r1b,amem,bmem,asp,bsp,chosenA,chosenB,srcA,srcB,sizeA,sizeB,slotA,slotB,sourceA,sourceB,k21a,k21b,k22a,k22b,k28a,k28b,_,_,_,_,eq23,eq20,eq21,eq22,eq28,publicEq⟩ :=
    select_first_setup_public_loans readyA readyB result (regs 28 (by simp)) (fun _ => table)
      (fun _ => sameMarkers) sp (regs 19 (by simp)) (regs 20 (by simp)) (regs 21 (by simp)) (regs 22 (by simp))
      (fun i lo hi => stops i (by omega) hi)
  have selectedA := observed_selection_exact ea da ctxA (ta.readReg64 .x0) chosenA
  have selectedB := observed_selection_exact eb db ctxB (tb.readReg64 .x0) chosenB
  obtain ⟨_,memFrameA,_⟩ := ARM64.discv5_session_find.equal.memorySafety _ _ _ ea da
  obtain ⟨_,memFrameB,_⟩ := ARM64.discv5_session_find.equal.memorySafety _ _ _ eb db
  have memA : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (linkedFind a)).Contains x → ta.mem.cells x = a.mem.cells x := by
    intro x away; rw [amem]; exact memFrameA x away
  have memB : ∀ x, ¬(Discv5.SessionFind.ARM64.stack (linkedFind b)).Contains x → tb.mem.cells x = b.mem.cells x := by
    intro x away; rw [bmem]; exact memFrameB x away
  obtain ⟨scan,setup,tailEq,scanA,scanB,readBoth,scanLen,setupEq⟩ := selectionLoans
  have dbSame : Discv5.SessionFind.ARM64.Completed (linkedFind b) ub xa := eqTrace.symm ▸ db
  have grants : ∀ e ∈ xa, Discv5.SessionFind.ARM64.Granted (linkedFind a) e ∧ Discv5.SessionFind.ARM64.Granted (linkedFind b) e := by
    intro e he
    exact ⟨grantA e he,grantB e (eqTrace ▸ he)⟩
  exact ⟨([observe a (.bl (-236))] ++ xa)++tail,ta,tb,runA.append selectA,runB.append selectB,⟨ua,ub,xa,tail,scan,setup,rfl,tailEq,readyA.loaded,⟨ta,selectA⟩,da,dbSame,grants,scanA,scanB,readBoth,scanLen,setupEq⟩,tapc,tbpc,l1a,l1b,r1a,r1b,eq23,eq20,eq21,eq22,eq28,publicEq,selectedA,selectedB,srcA.trans (frameA.2 19 (by simp)),srcB.trans (frameB.2 19 (by simp)),slotA,slotB,sourceA.trans (frameA.2 20 (by simp)),sourceB.trans (frameB.2 20 (by simp)),k21a.trans (frameA.2 21 (by simp)),k21b.trans (frameB.2 21 (by simp)),k22a.trans (frameA.2 22 (by simp)),k22b.trans (frameB.2 22 (by simp)),k28a.trans (frameA.2 28 (by simp)),k28b.trans (frameB.2 28 (by simp)),sizeA,sizeB,asp.trans frameA.1,bsp.trans frameB.1,memA,memB⟩
end Discv5.SessionPut.ARM64
