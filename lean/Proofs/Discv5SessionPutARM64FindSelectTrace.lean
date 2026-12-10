import Proofs.Discv5SessionPutARM64FindClassified
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def linkedFind (s : State) : State := (s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-236#64))

/-- Actual paired find, selection and first-copy setup. -/
theorem find_select_copy_public_trace {base stop : Address} {a b : State}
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
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      ImageLoaded base ta.mem ∧ ImageLoaded base tb.mem ∧ ta.status = .Running ∧ tb.status = .Running ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧ ta.readReg64 (.gpr 20) = tb.readReg64 (.gpr 20) ∧
      ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧ ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22) ∧
      ta.readReg64 (.gpr 28) = tb.readReg64 (.gpr 28) ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64)))
        ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) := by
  obtain ⟨ua,ub,xa,xb,da,db,result,finish⟩ :=
    find_call_public_trace_classified la lb ra rb pa pb outside ea eb same stopA stopB
  obtain ⟨head,runA,runB⟩ := finish (Discv5.SessionFind.ARM64.classified_completed ea da) (Discv5.SessionFind.ARM64.classified_completed eb db)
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
  obtain ⟨tail,ta,tb,selectA,selectB,tapc,tbpc,l1a,l1b,r1a,r1b,_,_,_,_,eq23,eq20,eq21,eq22,eq28,publicEq⟩ :=
    select_first_setup_return_public_trace readyA readyB result (regs 28 (by simp)) (fun _ => table)
      (fun _ => sameMarkers) sp (regs 19 (by simp)) (regs 20 (by simp)) (regs 21 (by simp)) (regs 22 (by simp))
      (fun i lo hi => stops i (by omega) hi)
  exact ⟨head++tail,ta,tb,runA.append selectA,runB.append selectB,tapc,tbpc,l1a,l1b,r1a,r1b,eq23,eq20,eq21,eq22,eq28,publicEq⟩
end Discv5.SessionPut.ARM64
