import Proofs.Discv5SessionPutARM64CopyTrace
import Proofs.Discv5SessionPutARM64KeysTrace
import Proofs.Discv5SessionPutARM64WriteTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem second_copy_keys_public_trace {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (42 : Site)) (pb : b.pc = sitePC base (42 : Site))
    (outside : sitePC base (42 : Site) ≠ stop)
    (ea : Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))))
    (eb : Discv5.Copy.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))))
    (calleeStopA : ¬Discv5.Copy.ARM64.Within ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))).pc 48 stop)
    (calleeStopB : ¬Discv5.Copy.ARM64.Within ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))).pc 48 stop)
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22)) :
    ∃ head ua ub, Replay base stop a head ua ∧ Replay base stop b head ub ∧
      ua.pc = sitePC base (43 : Site) ∧ ub.pc = sitePC base (43 : Site) ∧
      (KeyStageReady base stop ua → KeyStageReady base stop ub →
       ∃ full ta tb, Replay base stop a full ta ∧ Replay base stop b full tb ∧
         ta.pc = sitePC base (47 : Site) ∧ tb.pc = sitePC base (47 : Site)) := by
  obtain ⟨head,ua,ub,runA,runB,apc,bpc,_,_,akept,bkept⟩ :=
    second_copy_public_trace_state la lb ra rb pa pb outside ea eb same calleeStopA calleeStopB
  have a23 := copy_kept_reg akept 23 (by decide) (by decide) (by decide) (by decide)
  have b23 := copy_kept_reg bkept 23 (by decide) (by decide) (by decide) (by decide)
  have a21 := copy_kept_reg akept 21 (by decide) (by decide) (by decide) (by decide)
  have b21 := copy_kept_reg bkept 21 (by decide) (by decide) (by decide) (by decide)
  have a22 := copy_kept_reg akept 22 (by decide) (by decide) (by decide) (by decide)
  have b22 := copy_kept_reg bkept 22 (by decide) (by decide) (by decide) (by decide)
  have p23 : ua.readReg64 (.gpr 23) = ub.readReg64 (.gpr 23) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a23.trans (slot.trans b23.symm)
  have p21 : ua.readReg64 (.gpr 21) = ub.readReg64 (.gpr 21) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a21.trans (key0.trans b21.symm)
  have p22 : ua.readReg64 (.gpr 22) = ub.readReg64 (.gpr 22) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a22.trans (key1.trans b22.symm)
  refine ⟨head,ua,ub,runA,runB,apc,bpc,?_⟩
  intro readyA readyB
  obtain ⟨tail,ta,tb,writeA,writeB,_,tapc,tbpc⟩ := key_stage_address_trace_independent readyA readyB p21 p22 p23
  exact ⟨head++tail,ta,tb,runA.append writeA,runB.append writeB,tapc,tbpc⟩

theorem second_copy_return_public_trace {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (42 : Site)) (pb : b.pc = sitePC base (42 : Site))
    (outside : sitePC base (42 : Site) ≠ stop)
    (ea : Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))))
    (eb : Discv5.Copy.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))))
    (calleeStopA : ¬Discv5.Copy.ARM64.Within ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))).pc 48 stop)
    (calleeStopB : ¬Discv5.Copy.ARM64.Within ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))).pc 48 stop)
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (ctx : a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28)) :
    ∃ head ua ub, Replay base stop a head ua ∧ Replay base stop b head ub ∧
      ua.pc = sitePC base (43 : Site) ∧ ub.pc = sitePC base (43 : Site) ∧
      (WriteReady base stop ua → WriteReady base stop ub →
       ∃ full ta tb, Replay base stop a full ta ∧ Replay base stop b full tb ∧
         ta.pc = (finalWriteMem ua).read64 (ua.sp+8#64) ∧
         tb.pc = (finalWriteMem ub).read64 (ub.sp+8#64) ∧ ta.readReg64 .x0 = tb.readReg64 .x0) := by
  obtain ⟨head,ua,ub,runA,runB,apc,bpc,alive,blive,akept,bkept⟩ :=
    second_copy_public_trace_state la lb ra rb pa pb outside ea eb same calleeStopA calleeStopB
  have a23 := copy_kept_reg akept 23 (by decide) (by decide) (by decide) (by decide)
  have b23 := copy_kept_reg bkept 23 (by decide) (by decide) (by decide) (by decide)
  have a21 := copy_kept_reg akept 21 (by decide) (by decide) (by decide) (by decide)
  have b21 := copy_kept_reg bkept 21 (by decide) (by decide) (by decide) (by decide)
  have a22 := copy_kept_reg akept 22 (by decide) (by decide) (by decide) (by decide)
  have b22 := copy_kept_reg bkept 22 (by decide) (by decide) (by decide) (by decide)
  have a28 := copy_kept_reg akept 28 (by decide) (by decide) (by decide) (by decide)
  have b28 := copy_kept_reg bkept 28 (by decide) (by decide) (by decide) (by decide)
  have p28 : ua.readReg64 (.gpr 28) = ub.readReg64 (.gpr 28) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a28.trans (ctx.trans b28.symm)
  have asp := congrArg State.sp akept
  have bsp := congrArg State.sp bkept
  have psp : ua.sp = ub.sp := by
    have sameSP := same.sp
    simpa [Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64] using asp.trans (sameSP.trans bsp.symm)
  have p23 : ua.readReg64 (.gpr 23) = ub.readReg64 (.gpr 23) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a23.trans (slot.trans b23.symm)
  have p21 : ua.readReg64 (.gpr 21) = ub.readReg64 (.gpr 21) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a21.trans (key0.trans b21.symm)
  have p22 : ua.readReg64 (.gpr 22) = ub.readReg64 (.gpr 22) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a22.trans (key1.trans b22.symm)
  refine ⟨head,ua,ub,runA,runB,apc,bpc,?_⟩
  intro readyA readyB
  obtain ⟨tail,ta,tb,writeA,writeB,tapc,tbpc,ret⟩ := write_return_public_trace readyA readyB alive blive apc bpc p21 p22 p23 p28 psp
  exact ⟨head++tail,ta,tb,runA.append writeA,runB.append writeB,tapc,tbpc,ret⟩
end Discv5.SessionPut.ARM64
