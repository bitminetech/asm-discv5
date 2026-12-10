import Proofs.Discv5SessionPutARM64FindSelectTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem find_select_return_public_trace {base stop : Address} {a b : State}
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
    ∃ head ta tb, Replay base stop a head ta ∧ Replay base stop b head tb ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      (sitePC base (38 : Site) ≠ stop →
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
               (WriteReady base stop qa → WriteReady base stop qb →
                ∃ full za zb, Replay base stop a full za ∧ Replay base stop b full zb ∧
                  za.pc = (finalWriteMem qa).read64 (qa.sp+8#64) ∧ zb.pc = (finalWriteMem qb).read64 (qb.sp+8#64) ∧ za.readReg64 .x0 = zb.readReg64 .x0)))) := by
  obtain ⟨head,ta,tb,runA,runB,tapc,tbpc,l1a,l1b,r1a,r1b,eq23,eq20,eq21,eq22,eq28,publicEq⟩ :=
    find_select_copy_public_trace la lb ra rb pa pb outside ea eb same stopA stopB ctxA ctxB sepA sepB stops sameWord sameMarkers sameSP sameRegs
  refine ⟨head,ta,tb,runA,runB,tapc,tbpc,?_⟩
  intro stop38 e1a e1b stop1a stop1b stops2
  obtain ⟨mid,ua,ub,copyA,copyB,uapc,ubpc,after⟩ :=
    both_copies_return_public_trace l1a l1b r1a r1b tapc tbpc stop38 e1a e1b publicEq stop1a stop1b eq23 eq20 eq21 eq22 eq28 stops2
  refine ⟨head++mid,ua,ub,runA.append copyA,runB.append copyB,uapc,ubpc,?_⟩
  intro imageA imageB
  obtain ⟨next,va,vb,prepA,prepB,vapc,vbpc,finish⟩ := after imageA imageB
  refine ⟨head++next,va,vb,runA.append prepA,runB.append prepB,vapc,vbpc,?_⟩
  intro e2a e2b stop2a stop2b l2a l2b r2a r2b stop42
  obtain ⟨tail,qa,qb,copy2A,copy2B,qapc,qbpc,write⟩ := finish e2a e2b stop2a stop2b l2a l2b r2a r2b stop42
  refine ⟨head++tail,qa,qb,runA.append copy2A,runB.append copy2B,qapc,qbpc,?_⟩
  intro readyA readyB
  obtain ⟨final,za,zb,writeA,writeB,zapc,zbpc,ret⟩ := write readyA readyB
  exact ⟨head++final,za,zb,runA.append writeA,runB.append writeB,zapc,zbpc,ret⟩

end Discv5.SessionPut.ARM64
