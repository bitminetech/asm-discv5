import Proofs.Discv5SessionPutARM64CopyTrace
import Proofs.Discv5SessionPutARM64PrepareTrace
import Proofs.Discv5SessionPutARM64CopyKeysTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem first_copy_second_setup_public_trace {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (38 : Site)) (pb : b.pc = sitePC base (38 : Site))
    (outside : sitePC base (38 : Site) ≠ stop)
    (ea : Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))))
    (eb : Discv5.Copy.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (calleeStopA : ¬Discv5.Copy.ARM64.Within ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))).pc 48 stop)
    (calleeStopB : ¬Discv5.Copy.ARM64.Within ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))).pc 48 stop)
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (source : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ head ua ub, Replay base stop a head ua ∧ Replay base stop b head ub ∧
      ua.pc = sitePC base (39 : Site) ∧ ub.pc = sitePC base (39 : Site) ∧
      (ImageLoaded base ua.mem → ImageLoaded base ub.mem →
       ∃ full ta tb, Replay base stop a full ta ∧ Replay base stop b full tb ∧
         ta.pc = sitePC base (42 : Site) ∧ tb.pc = sitePC base (42 : Site) ∧
         Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64)))
           ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64)))) := by
  obtain ⟨head,ua,ub,runA,runB,apc,bpc,alive,blive,akept,bkept⟩ :=
    first_copy_public_trace_state la lb ra rb pa pb outside ea eb same calleeStopA calleeStopB
  have a23 := copy_kept_reg akept 23 (by decide) (by decide) (by decide) (by decide)
  have b23 := copy_kept_reg bkept 23 (by decide) (by decide) (by decide) (by decide)
  have a20 := copy_kept_reg akept 20 (by decide) (by decide) (by decide) (by decide)
  have b20 := copy_kept_reg bkept 20 (by decide) (by decide) (by decide) (by decide)
  have asp := congrArg State.sp akept
  have bsp := congrArg State.sp bkept
  have p23 : ua.readReg64 (.gpr 23) = ub.readReg64 (.gpr 23) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a23.trans (slot.trans b23.symm)
  have p20 : ua.readReg64 (.gpr 20) = ub.readReg64 (.gpr 20) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a20.trans (source.trans b20.symm)
  have psp : ua.sp = ub.sp := by
    have sameSP := same.sp
    simpa [Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64] using asp.trans (sameSP.trans bsp.symm)
  refine ⟨head,ua,ub,runA,runB,apc,bpc,?_⟩
  intro imageA imageB
  obtain ⟨tailA,ta,prepA,eqA,tapc,ax0,ax1,ax2,_,tasp,_,_⟩ := prepare_second_copy_regs_trace imageA alive apc stops
  obtain ⟨tailB,tb,prepB,eqB,tbpc,bx0,bx1,bx2,_,tbsp,_,_⟩ := prepare_second_copy_regs_trace imageB blive bpc stops
  have eq0 : ta.readReg64 .x0 = tb.readReg64 .x0 := ax0.trans ((congrArg (fun x => x+32#64) p23).trans bx0.symm)
  have eq1 : ta.readReg64 .x1 = tb.readReg64 .x1 := ax1.trans (p20.trans bx1.symm)
  have eq2 : ta.readReg64 .x2 = tb.readReg64 .x2 := ax2.trans bx2.symm
  have eqsp : ta.sp = tb.sp := tasp.trans (psp.trans tbsp.symm)
  have tailEq : tailA = tailB := eqA.trans eqB.symm
  refine ⟨head++tailA,ta,tb,runA.append prepA,?_,tapc,tbpc,?_⟩
  · rw [tailEq]; exact runB.append prepB
  · exact linked_copy_public_eq ta tb (-7128#64) (tapc.trans tbpc.symm) eqsp eq0 eq1 eq2

theorem both_copies_public_trace {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (38 : Site)) (pb : b.pc = sitePC base (38 : Site))
    (outside : sitePC base (38 : Site) ≠ stop)
    (ea : Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))))
    (eb : Discv5.Copy.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (calleeStopA : ¬Discv5.Copy.ARM64.Within ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))).pc 48 stop)
    (calleeStopB : ¬Discv5.Copy.ARM64.Within ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))).pc 48 stop)
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (source : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ head ua ub, Replay base stop a head ua ∧ Replay base stop b head ub ∧
      ua.pc = sitePC base (39 : Site) ∧ ub.pc = sitePC base (39 : Site) ∧
      (ImageLoaded base ua.mem → ImageLoaded base ub.mem →
       ∃ mid ta tb, Replay base stop a mid ta ∧ Replay base stop b mid tb ∧
         ta.pc = sitePC base (42 : Site) ∧ tb.pc = sitePC base (42 : Site) ∧
         (Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) →
          Discv5.Copy.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) →
          ¬Discv5.Copy.ARM64.Within ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))).pc 48 stop →
          ¬Discv5.Copy.ARM64.Within ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))).pc 48 stop →
          ImageLoaded base ta.mem → ImageLoaded base tb.mem → ta.status = .Running → tb.status = .Running →
          sitePC base (42 : Site) ≠ stop →
          ∃ full qa qb, Replay base stop a full qa ∧ Replay base stop b full qb)) := by
  obtain ⟨head,ua,ub,runA,runB,apc,bpc,next⟩ :=
    first_copy_second_setup_public_trace la lb ra rb pa pb outside ea eb same calleeStopA calleeStopB slot source stops
  refine ⟨head,ua,ub,runA,runB,apc,bpc,?_⟩
  intro imageA imageB
  obtain ⟨mid,ta,tb,prepA,prepB,tapc,tbpc,publicEq⟩ := next imageA imageB
  refine ⟨mid,ta,tb,prepA,prepB,tapc,tbpc,?_⟩
  intro e2a e2b stop2a stop2b l2a l2b r2a r2b outside2
  obtain ⟨tail,qa,qb,copyA,copyB⟩ := second_copy_public_trace l2a l2b r2a r2b tapc tbpc outside2 e2a e2b publicEq stop2a stop2b
  exact ⟨mid++tail,qa,qb,prepA.append copyA,prepB.append copyB⟩


theorem first_copy_second_setup_keys_public_trace {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (38 : Site)) (pb : b.pc = sitePC base (38 : Site))
    (outside : sitePC base (38 : Site) ≠ stop)
    (ea : Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))))
    (eb : Discv5.Copy.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (calleeStopA : ¬Discv5.Copy.ARM64.Within ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))).pc 48 stop)
    (calleeStopB : ¬Discv5.Copy.ARM64.Within ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))).pc 48 stop)
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (source : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ head ua ub, Replay base stop a head ua ∧ Replay base stop b head ub ∧
      ua.pc = sitePC base (39 : Site) ∧ ub.pc = sitePC base (39 : Site) ∧
      (ImageLoaded base ua.mem → ImageLoaded base ub.mem →
       ∃ full ta tb, Replay base stop a full ta ∧ Replay base stop b full tb ∧
         ta.pc = sitePC base (42 : Site) ∧ tb.pc = sitePC base (42 : Site) ∧
         Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64)))
           ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) ∧
         ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧
         ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧ ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22)) := by
  obtain ⟨head,ua,ub,runA,runB,apc,bpc,alive,blive,akept,bkept⟩ :=
    first_copy_public_trace_state la lb ra rb pa pb outside ea eb same calleeStopA calleeStopB
  have a23 := copy_kept_reg akept 23 (by decide) (by decide) (by decide) (by decide)
  have b23 := copy_kept_reg bkept 23 (by decide) (by decide) (by decide) (by decide)
  have a20 := copy_kept_reg akept 20 (by decide) (by decide) (by decide) (by decide)
  have b20 := copy_kept_reg bkept 20 (by decide) (by decide) (by decide) (by decide)
  have a21 := copy_kept_reg akept 21 (by decide) (by decide) (by decide) (by decide)
  have b21 := copy_kept_reg bkept 21 (by decide) (by decide) (by decide) (by decide)
  have a22 := copy_kept_reg akept 22 (by decide) (by decide) (by decide) (by decide)
  have b22 := copy_kept_reg bkept 22 (by decide) (by decide) (by decide) (by decide)
  have p21 : ua.readReg64 (.gpr 21) = ub.readReg64 (.gpr 21) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a21.trans (key0.trans b21.symm)
  have p22 : ua.readReg64 (.gpr 22) = ub.readReg64 (.gpr 22) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a22.trans (key1.trans b22.symm)
  have asp := congrArg State.sp akept
  have bsp := congrArg State.sp bkept
  have p23 : ua.readReg64 (.gpr 23) = ub.readReg64 (.gpr 23) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a23.trans (slot.trans b23.symm)
  have p20 : ua.readReg64 (.gpr 20) = ub.readReg64 (.gpr 20) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a20.trans (source.trans b20.symm)
  have psp : ua.sp = ub.sp := by
    have sameSP := same.sp
    simpa [Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64] using asp.trans (sameSP.trans bsp.symm)
  refine ⟨head,ua,ub,runA,runB,apc,bpc,?_⟩
  intro imageA imageB
  obtain ⟨tailA,ta,prepA,eqA,tapc,ax0,ax1,ax2,_,tasp,_,arest⟩ := prepare_second_copy_regs_trace imageA alive apc stops
  obtain ⟨tailB,tb,prepB,eqB,tbpc,bx0,bx1,bx2,_,tbsp,_,brest⟩ := prepare_second_copy_regs_trace imageB blive bpc stops
  have eq0 : ta.readReg64 .x0 = tb.readReg64 .x0 := ax0.trans ((congrArg (fun x => x+32#64) p23).trans bx0.symm)
  have eq1 : ta.readReg64 .x1 = tb.readReg64 .x1 := ax1.trans (p20.trans bx1.symm)
  have eq2 : ta.readReg64 .x2 = tb.readReg64 .x2 := ax2.trans bx2.symm
  have eqsp : ta.sp = tb.sp := tasp.trans (psp.trans tbsp.symm)
  have eq23 := (arest 23 (by decide) (by decide) (by decide)).trans (p23.trans (brest 23 (by decide) (by decide) (by decide)).symm)
  have eq21 := (arest 21 (by decide) (by decide) (by decide)).trans (p21.trans (brest 21 (by decide) (by decide) (by decide)).symm)
  have eq22 := (arest 22 (by decide) (by decide) (by decide)).trans (p22.trans (brest 22 (by decide) (by decide) (by decide)).symm)
  have tailEq : tailA = tailB := eqA.trans eqB.symm
  refine ⟨head++tailA,ta,tb,runA.append prepA,?_,tapc,tbpc,?_,eq23,eq21,eq22⟩
  · rw [tailEq]; exact runB.append prepB
  · exact linked_copy_public_eq ta tb (-7128#64) (tapc.trans tbpc.symm) eqsp eq0 eq1 eq2

theorem both_copies_keys_public_trace {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (38 : Site)) (pb : b.pc = sitePC base (38 : Site))
    (outside : sitePC base (38 : Site) ≠ stop)
    (ea : Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))))
    (eb : Discv5.Copy.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (calleeStopA : ¬Discv5.Copy.ARM64.Within ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))).pc 48 stop)
    (calleeStopB : ¬Discv5.Copy.ARM64.Within ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))).pc 48 stop)
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (source : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ head ua ub, Replay base stop a head ua ∧ Replay base stop b head ub ∧
      ua.pc = sitePC base (39 : Site) ∧ ub.pc = sitePC base (39 : Site) ∧
      (ImageLoaded base ua.mem → ImageLoaded base ub.mem →
       ∃ mid ta tb, Replay base stop a mid ta ∧ Replay base stop b mid tb ∧
         ta.pc = sitePC base (42 : Site) ∧ tb.pc = sitePC base (42 : Site) ∧
         (Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) →
          Discv5.Copy.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) →
          ¬Discv5.Copy.ARM64.Within ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))).pc 48 stop →
          ¬Discv5.Copy.ARM64.Within ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))).pc 48 stop →
          ImageLoaded base ta.mem → ImageLoaded base tb.mem → ta.status = .Running → tb.status = .Running →
          sitePC base (42 : Site) ≠ stop →
          ∃ partTrace qa qb, Replay base stop a partTrace qa ∧ Replay base stop b partTrace qb ∧
            qa.pc = sitePC base (43 : Site) ∧ qb.pc = sitePC base (43 : Site) ∧
            (KeyStageReady base stop qa → KeyStageReady base stop qb →
              ∃ full za zb, Replay base stop a full za ∧ Replay base stop b full zb ∧
                za.pc = sitePC base (47 : Site) ∧ zb.pc = sitePC base (47 : Site)))) := by
  obtain ⟨head,ua,ub,runA,runB,apc,bpc,next⟩ :=
    first_copy_second_setup_keys_public_trace la lb ra rb pa pb outside ea eb same calleeStopA calleeStopB slot source key0 key1 stops
  refine ⟨head,ua,ub,runA,runB,apc,bpc,?_⟩
  intro imageA imageB
  obtain ⟨mid,ta,tb,prepA,prepB,tapc,tbpc,publicEq,eq23,eq21,eq22⟩ := next imageA imageB
  refine ⟨mid,ta,tb,prepA,prepB,tapc,tbpc,?_⟩
  intro e2a e2b stop2a stop2b l2a l2b r2a r2b outside2
  obtain ⟨tail,qa,qb,copyA,copyB,qapc,qbpc,finish⟩ :=
    second_copy_keys_public_trace l2a l2b r2a r2b tapc tbpc outside2 e2a e2b publicEq stop2a stop2b eq23 eq21 eq22
  refine ⟨mid++tail,qa,qb,prepA.append copyA,prepB.append copyB,qapc,qbpc,?_⟩
  intro readyA readyB
  obtain ⟨final,za,zb,writeA,writeB,zapc,zbpc⟩ := finish readyA readyB
  exact ⟨mid++final,za,zb,prepA.append writeA,prepB.append writeB,zapc,zbpc⟩

end Discv5.SessionPut.ARM64
