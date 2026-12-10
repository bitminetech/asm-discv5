import Proofs.Discv5SessionPutARM64SetupTrace
import Proofs.Discv5SessionPutARM64PrepareTrace
import Proofs.Discv5SessionPutARM64BothCopyTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem select_first_setup_public_trace {base stop : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot}
    (ha : SelectReady base stop a aslots) (hb : SelectReady base stop b bslots)
    (result : a.readReg64 .x0 = b.readReg64 .x0)
    (ctx : a.readReg64 .x0 = 0#64 → a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (table : a.readReg64 .x0 = 0#64 → a.mem.read64 (a.readReg64 (.gpr 28)+8#64) = b.mem.read64 (b.readReg64 (.gpr 28)+8#64))
    (markers : a.readReg64 .x0 = 0#64 → ∀ i < 256, (aslots i).marker = (bslots i).marker)
    (sp : a.sp = b.sp) (src : a.readReg64 (.gpr 19) = b.readReg64 (.gpr 19))
    (src2 : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (stops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧ ta.readReg64 .x1 = tb.readReg64 .x1 ∧
      ta.readReg64 .x2 = tb.readReg64 .x2 ∧ ta.sp = tb.sp ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧ ta.readReg64 (.gpr 20) = tb.readReg64 (.gpr 20) ∧
      ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧ ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22) ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64)))
        ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) := by
  obtain ⟨head,ua,ub,firstA,firstB,apc,bpc,slots,am,bm,ast,bst,asp,bsp,regs⟩ :=
    select_after_find_public_trace ha hb result ctx table markers
  have imageA : ImageLoaded base ua.mem := am ▸ ha.loaded
  have imageB : ImageLoaded base ub.mem := bm ▸ hb.loaded
  obtain ⟨tailA,ta,pa,eqA,tapc,ax0,ax1,ax2,_,tasp,_,akept⟩ := prepare_first_copy_trace imageA (ast.trans ha.running) apc stops
  obtain ⟨tailB,tb,pb,eqB,tbpc,bx0,bx1,bx2,_,tbsp,_,bkept⟩ := prepare_first_copy_trace imageB (bst.trans hb.running) bpc stops
  have a19 := (regs 19 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have b19 := (regs 19 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have eq0 : ta.readReg64 .x0 = tb.readReg64 .x0 := ax0.trans (slots.trans bx0.symm)
  have eq1 : ta.readReg64 .x1 = tb.readReg64 .x1 := ax1.trans (a19.trans (src.trans (b19.symm.trans bx1.symm)))
  have eq2 : ta.readReg64 .x2 = tb.readReg64 .x2 := ax2.trans bx2.symm
  have eqsp : ta.sp = tb.sp := tasp.trans (asp.trans (sp.trans (bsp.symm.trans tbsp.symm)))
  have a23 := akept 23 (by decide) (by decide) (by decide)
  have b23 := bkept 23 (by decide) (by decide) (by decide)
  have a20 := (akept 20 (by decide) (by decide) (by decide)).trans (regs 20 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have b20 := (bkept 20 (by decide) (by decide) (by decide)).trans (regs 20 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have eq23 := a23.trans (slots.trans b23.symm)
  have eq20 := a20.trans (src2.trans b20.symm)
  have a21 := (akept 21 (by decide) (by decide) (by decide)).trans (regs 21 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have b21 := (bkept 21 (by decide) (by decide) (by decide)).trans (regs 21 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have a22 := (akept 22 (by decide) (by decide) (by decide)).trans (regs 22 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have b22 := (bkept 22 (by decide) (by decide) (by decide)).trans (regs 22 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have eq21 := a21.trans (key0.trans b21.symm)
  have eq22 := a22.trans (key1.trans b22.symm)
  have sameTail : tailA = tailB := eqA.trans eqB.symm
  refine ⟨head++tailA,ta,tb,firstA.append pa,?_,tapc,tbpc,eq0,eq1,eq2,eqsp,eq23,eq20,eq21,eq22,?_⟩
  · rw [sameTail]; exact firstB.append pb
  · exact linked_copy_public_eq ta tb (-7112#64) (tapc.trans tbpc.symm) eqsp eq0 eq1 eq2

theorem select_first_copy_public_trace {base stop : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot}
    (ha : SelectReady base stop a aslots) (hb : SelectReady base stop b bslots)
    (result : a.readReg64 .x0 = b.readReg64 .x0)
    (ctx : a.readReg64 .x0 = 0#64 → a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (table : a.readReg64 .x0 = 0#64 → a.mem.read64 (a.readReg64 (.gpr 28)+8#64) = b.mem.read64 (b.readReg64 (.gpr 28)+8#64))
    (markers : a.readReg64 .x0 = 0#64 → ∀ i < 256, (aslots i).marker = (bslots i).marker)
    (sp : a.sp = b.sp) (src : a.readReg64 (.gpr 19) = b.readReg64 (.gpr 19))
    (src2 : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (stops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      (Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) →
       Discv5.Copy.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) →
       ¬Discv5.Copy.ARM64.Within ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))).pc 48 stop →
       ¬Discv5.Copy.ARM64.Within ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))).pc 48 stop →
       ImageLoaded base ta.mem → ImageLoaded base tb.mem → ta.status = .Running → tb.status = .Running →
       sitePC base (38 : Site) ≠ stop →
       ∃ full ua ub, Replay base stop a full ua ∧ Replay base stop b full ub) := by
  obtain ⟨head,ta,tb,runA,runB,tapc,tbpc,_,_,_,_,_,_,_,_,publicEq⟩ :=
    select_first_setup_public_trace ha hb result ctx table markers sp src src2 key0 key1 stops
  refine ⟨head,ta,tb,runA,runB,tapc,tbpc,?_⟩
  intro ea eb stopA stopB la lb ra rb outside
  obtain ⟨tail,ua,ub,copyA,copyB⟩ := first_copy_public_trace la lb ra rb tapc tbpc outside ea eb publicEq stopA stopB
  exact ⟨head++tail,ua,ub,runA.append copyA,runB.append copyB⟩


theorem selection_both_copies_public_trace {base stop : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot}
    (ha : SelectReady base stop a aslots) (hb : SelectReady base stop b bslots)
    (result : a.readReg64 .x0 = b.readReg64 .x0)
    (ctx : a.readReg64 .x0 = 0#64 → a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (table : a.readReg64 .x0 = 0#64 → a.mem.read64 (a.readReg64 (.gpr 28)+8#64) = b.mem.read64 (b.readReg64 (.gpr 28)+8#64))
    (markers : a.readReg64 .x0 = 0#64 → ∀ i < 256, (aslots i).marker = (bslots i).marker)
    (sp : a.sp = b.sp) (src : a.readReg64 (.gpr 19) = b.readReg64 (.gpr 19))
    (src2 : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (stops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ head ta tb, Replay base stop a head ta ∧ Replay base stop b head tb ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      (ImageLoaded base ta.mem → ImageLoaded base tb.mem → ta.status = .Running → tb.status = .Running →
       sitePC base (38 : Site) ≠ stop →
       Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) →
       Discv5.Copy.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) →
       ¬Discv5.Copy.ARM64.Within ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))).pc 48 stop →
       ¬Discv5.Copy.ARM64.Within ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))).pc 48 stop →
       (∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) →
       ∃ mid ua ub, Replay base stop a mid ua ∧ Replay base stop b mid ub ∧
         ua.pc = sitePC base (39 : Site) ∧ ub.pc = sitePC base (39 : Site) ∧
         (ImageLoaded base ua.mem → ImageLoaded base ub.mem →
          ∃ next va vb, Replay base stop a next va ∧ Replay base stop b next vb ∧
            va.pc = sitePC base (42 : Site) ∧ vb.pc = sitePC base (42 : Site) ∧
            (Discv5.Copy.ARM64.Entry ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7128#64))) →
             Discv5.Copy.ARM64.Entry ((vb.writeReg64 .lr (vb.pc+4#64)).setPC (vb.pc+(-7128#64))) →
             ¬Discv5.Copy.ARM64.Within ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7128#64))).pc 48 stop →
             ¬Discv5.Copy.ARM64.Within ((vb.writeReg64 .lr (vb.pc+4#64)).setPC (vb.pc+(-7128#64))).pc 48 stop →
             ImageLoaded base va.mem → ImageLoaded base vb.mem → va.status = .Running → vb.status = .Running →
             sitePC base (42 : Site) ≠ stop →
             ∃ full qa qb, Replay base stop a full qa ∧ Replay base stop b full qb))) := by
  obtain ⟨head,ta,tb,runA,runB,tapc,tbpc,_,_,_,_,eq23,eq20,_,_,publicEq⟩ :=
    select_first_setup_public_trace ha hb result ctx table markers sp src src2 key0 key1 stops
  refine ⟨head,ta,tb,runA,runB,tapc,tbpc,?_⟩
  intro l1a l1b r1a r1b stop38 e1a e1b stop1a stop1b stops2
  obtain ⟨mid,ua,ub,copyA,copyB,uapc,ubpc,after⟩ :=
    both_copies_public_trace l1a l1b r1a r1b tapc tbpc stop38 e1a e1b publicEq stop1a stop1b eq23 eq20 stops2
  refine ⟨head++mid,ua,ub,runA.append copyA,runB.append copyB,uapc,ubpc,?_⟩
  intro imageA imageB
  obtain ⟨next,va,vb,prepA,prepB,vapc,vbpc,finish⟩ := after imageA imageB
  refine ⟨head++next,va,vb,runA.append prepA,runB.append prepB,vapc,vbpc,?_⟩
  intro e2a e2b stop2a stop2b l2a l2b r2a r2b stop42
  obtain ⟨tail,qa,qb,copy2A,copy2B⟩ := finish e2a e2b stop2a stop2b l2a l2b r2a r2b stop42
  exact ⟨head++tail,qa,qb,runA.append copy2A,runB.append copy2B⟩


theorem selection_copies_keys_public_trace {base stop : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot}
    (ha : SelectReady base stop a aslots) (hb : SelectReady base stop b bslots)
    (result : a.readReg64 .x0 = b.readReg64 .x0)
    (ctx : a.readReg64 .x0 = 0#64 → a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (table : a.readReg64 .x0 = 0#64 → a.mem.read64 (a.readReg64 (.gpr 28)+8#64) = b.mem.read64 (b.readReg64 (.gpr 28)+8#64))
    (markers : a.readReg64 .x0 = 0#64 → ∀ i < 256, (aslots i).marker = (bslots i).marker)
    (sp : a.sp = b.sp) (src : a.readReg64 (.gpr 19) = b.readReg64 (.gpr 19))
    (src2 : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (stops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ head ta tb, Replay base stop a head ta ∧ Replay base stop b head tb ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      (ImageLoaded base ta.mem → ImageLoaded base tb.mem → ta.status = .Running → tb.status = .Running →
       sitePC base (38 : Site) ≠ stop →
       Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))) →
       Discv5.Copy.ARM64.Entry ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) →
       ¬Discv5.Copy.ARM64.Within ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64))).pc 48 stop →
       ¬Discv5.Copy.ARM64.Within ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))).pc 48 stop →
       (∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) →
       ∃ mid ua ub, Replay base stop a mid ua ∧ Replay base stop b mid ub ∧
         ua.pc = sitePC base (39 : Site) ∧ ub.pc = sitePC base (39 : Site) ∧
         (ImageLoaded base ua.mem → ImageLoaded base ub.mem →
          ∃ next va vb, Replay base stop a next va ∧ Replay base stop b next vb ∧
            va.pc = sitePC base (42 : Site) ∧ vb.pc = sitePC base (42 : Site) ∧
            (Discv5.Copy.ARM64.Entry ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7128#64))) →
             Discv5.Copy.ARM64.Entry ((vb.writeReg64 .lr (vb.pc+4#64)).setPC (vb.pc+(-7128#64))) →
             ¬Discv5.Copy.ARM64.Within ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7128#64))).pc 48 stop →
             ¬Discv5.Copy.ARM64.Within ((vb.writeReg64 .lr (vb.pc+4#64)).setPC (vb.pc+(-7128#64))).pc 48 stop →
             ImageLoaded base va.mem → ImageLoaded base vb.mem → va.status = .Running → vb.status = .Running →
             sitePC base (42 : Site) ≠ stop →
             ∃ partTrace qa qb, Replay base stop a partTrace qa ∧ Replay base stop b partTrace qb ∧
               qa.pc = sitePC base (43 : Site) ∧ qb.pc = sitePC base (43 : Site) ∧
               (KeyStageReady base stop qa → KeyStageReady base stop qb →
                ∃ full za zb, Replay base stop a full za ∧ Replay base stop b full zb ∧
                  za.pc = sitePC base (47 : Site) ∧ zb.pc = sitePC base (47 : Site))))) := by
  obtain ⟨head,ta,tb,runA,runB,tapc,tbpc,_,_,_,_,eq23,eq20,eq21,eq22,publicEq⟩ :=
    select_first_setup_public_trace ha hb result ctx table markers sp src src2 key0 key1 stops
  refine ⟨head,ta,tb,runA,runB,tapc,tbpc,?_⟩
  intro l1a l1b r1a r1b stop38 e1a e1b stop1a stop1b stops2
  obtain ⟨mid,ua,ub,copyA,copyB,uapc,ubpc,after⟩ :=
    both_copies_keys_public_trace l1a l1b r1a r1b tapc tbpc stop38 e1a e1b publicEq stop1a stop1b eq23 eq20 eq21 eq22 stops2
  refine ⟨head++mid,ua,ub,runA.append copyA,runB.append copyB,uapc,ubpc,?_⟩
  intro imageA imageB
  obtain ⟨next,va,vb,prepA,prepB,vapc,vbpc,finish⟩ := after imageA imageB
  refine ⟨head++next,va,vb,runA.append prepA,runB.append prepB,vapc,vbpc,?_⟩
  intro e2a e2b stop2a stop2b l2a l2b r2a r2b stop42
  obtain ⟨tail,qa,qb,copy2A,copy2B,qapc,qbpc,write⟩ := finish e2a e2b stop2a stop2b l2a l2b r2a r2b stop42
  refine ⟨head++tail,qa,qb,runA.append copy2A,runB.append copy2B,qapc,qbpc,?_⟩
  intro readyA readyB
  obtain ⟨final,za,zb,writeA,writeB,zapc,zbpc⟩ := write readyA readyB
  exact ⟨head++final,za,zb,runA.append writeA,runB.append writeB,zapc,zbpc⟩

end Discv5.SessionPut.ARM64
