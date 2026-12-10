import Proofs.Discv5SessionPutARM64FindClassified
import Proofs.Discv5SessionPutARM64PrologueTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Compose actual parent entry replay with the checked linked find replay.
The callee entry conditions remain explicit at the call. -/
theorem entry_find_public_trace {base stop : Address} {a b ta tb : State} {head : List Access}
    (runA : Replay base stop a head ta) (runB : Replay base stop b head tb)
    (la : ImageLoaded base ta.mem) (lb : ImageLoaded base tb.mem)
    (ra : ta.status = .Running) (rb : tb.status = .Running)
    (pa : ta.pc = sitePC base (15 : Site)) (pb : tb.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-236#64))))
    (eb : Discv5.SessionFind.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-236#64))))
    (same : FindPublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-236#64)))
      ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-236#64))))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-236#64))) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-236#64))) stop)
    :
    ∃ trace ua ub, Replay base stop a trace ua ∧ Replay base stop b trace ub ∧
      ua.readReg64 .x0 = ub.readReg64 .x0 ∧ ua.pc = sitePC base (16 : Site) ∧ ub.pc = sitePC base (16 : Site) := by
  obtain ⟨tail,ua,ub,childA,childB,eq,apc,bpc⟩ :=
    find_call_public_trace_closed la lb ra rb pa pb outside ea eb same stopA stopB
  exact ⟨head++tail,ua,ub,runA.append childA,runB.append childB,eq,apc,bpc⟩

theorem entry_find_public_trace_state {base stop : Address} {a b ta tb : State} {head : List Access}
    (runA : Replay base stop a head ta) (runB : Replay base stop b head tb)
    (la : ImageLoaded base ta.mem) (lb : ImageLoaded base tb.mem)
    (ra : ta.status = .Running) (rb : tb.status = .Running)
    (pa : ta.pc = sitePC base (15 : Site)) (pb : tb.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-236#64))))
    (eb : Discv5.SessionFind.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-236#64))))
    (same : FindPublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-236#64)))
      ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-236#64))))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-236#64))) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-236#64))) stop)
    (sameSP : ta.sp = tb.sp)
    (sameRegs : ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 28) → ta.readReg64 (.gpr r) = tb.readReg64 (.gpr r))
    :
    ∃ trace ua ub, Replay base stop a trace ua ∧ Replay base stop b trace ub ∧
      ua.readReg64 .x0 = ub.readReg64 .x0 ∧ ua.pc = sitePC base (16 : Site) ∧ ub.pc = sitePC base (16 : Site) ∧
      ua.sp = ub.sp ∧ (∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 28) →
        ua.readReg64 (.gpr r) = ub.readReg64 (.gpr r)) := by
  obtain ⟨tail,ua,ub,childA,childB,eq,apc,bpc,spA,spB,regs⟩ :=
    find_call_public_trace_state_closed la lb ra rb pa pb outside ea eb same stopA stopB
  refine ⟨head++tail,ua,ub,runA.append childA,runB.append childB,eq,apc,bpc,spA.trans (sameSP.trans spB.symm),?_⟩
  intro r h
  have expanded : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28 := by
    rcases h with h|h|h|h|h <;> simp [h]
  exact (regs r expanded).1.trans ((sameRegs r h).trans (regs r expanded).2.symm)


theorem entry_argument_public_registers {a b ta tb : State}
    (a28 : ta.readReg64 (.gpr 28) = a.readReg64 .x0) (b28 : tb.readReg64 (.gpr 28) = b.readReg64 .x0)
    (a19 : ta.readReg64 (.gpr 19) = a.readReg64 .x1) (b19 : tb.readReg64 (.gpr 19) = b.readReg64 .x1)
    (a20 : ta.readReg64 (.gpr 20) = a.readReg64 .x2) (b20 : tb.readReg64 (.gpr 20) = b.readReg64 .x2)
    (a21 : ta.readReg64 (.gpr 21) = a.readReg64 .x3) (b21 : tb.readReg64 (.gpr 21) = b.readReg64 .x3)
    (a22 : ta.readReg64 (.gpr 22) = a.readReg64 .x4) (b22 : tb.readReg64 (.gpr 22) = b.readReg64 .x4)
    (x0 : a.readReg64 .x0 = b.readReg64 .x0) (x1 : a.readReg64 .x1 = b.readReg64 .x1)
    (x2 : a.readReg64 .x2 = b.readReg64 .x2) (x3 : a.readReg64 .x3 = b.readReg64 .x3)
    (x4 : a.readReg64 .x4 = b.readReg64 .x4) :
    ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 28) →
      ta.readReg64 (.gpr r) = tb.readReg64 (.gpr r) := by
  intro r h
  rcases h with h|h|h|h|h <;> subst r
  · exact a19.trans (x1.trans b19.symm)
  · exact a20.trans (x2.trans b20.symm)
  · exact a21.trans (x3.trans b21.symm)
  · exact a22.trans (x4.trans b22.symm)
  · exact a28.trans (x0.trans b28.symm)

end Discv5.SessionPut.ARM64
