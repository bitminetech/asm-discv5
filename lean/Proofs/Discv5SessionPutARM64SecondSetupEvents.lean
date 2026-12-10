import Proofs.Discv5SessionPutARM64BothCopyReturnTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem after_first_copy_prepare_public_events {base stop : Address} {a b ua ub : State}
    (apc : ua.pc = sitePC base (39 : Site)) (bpc : ub.pc = sitePC base (39 : Site))
    (alive : ua.status = .Running) (blive : ub.status = .Running)
    (akept : Discv5.Copy.ARM64.kept ua = Discv5.Copy.ARM64.kept ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))))
    (bkept : Discv5.Copy.ARM64.kept ub = Discv5.Copy.ARM64.kept ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))) ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (source : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (ctx : a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (imageA : ImageLoaded base ua.mem) (imageB : ImageLoaded base ub.mem)
    (stops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop) :
    ∃ tail ta tb, Replay base stop ua tail ta ∧ Replay base stop ub tail tb ∧
      tail = [⟨sitePC base (39 : Site),none,none⟩,⟨sitePC base (40 : Site),none,none⟩,⟨sitePC base (41 : Site),none,none⟩] ∧
      ta.pc = sitePC base (42 : Site) ∧ tb.pc = sitePC base (42 : Site) ∧
      ta.readReg64 .x0 = a.readReg64 (.gpr 23)+32#64 ∧ tb.readReg64 .x0 = b.readReg64 (.gpr 23)+32#64 ∧
      ta.readReg64 .x1 = a.readReg64 (.gpr 20) ∧ tb.readReg64 .x1 = b.readReg64 (.gpr 20) ∧
      ta.readReg64 .x2 = 32#64 ∧ tb.readReg64 .x2 = 32#64 ∧
      ta.mem = ua.mem ∧ tb.mem = ub.mem ∧ ta.sp = a.sp ∧ tb.sp = b.sp ∧ ta.status = .Running ∧ tb.status = .Running ∧
      (∀ r : BitVec 5, (r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28) → ta.readReg64 (.gpr r) = a.readReg64 (.gpr r) ∧ tb.readReg64 (.gpr r) = b.readReg64 (.gpr r)) ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64)))
        ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧
      ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧ ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22) ∧ ta.readReg64 (.gpr 28) = tb.readReg64 (.gpr 28) := by
  have a23 := copy_kept_reg akept 23 (by decide) (by decide) (by decide) (by decide)
  have b23 := copy_kept_reg bkept 23 (by decide) (by decide) (by decide) (by decide)
  have a20 := copy_kept_reg akept 20 (by decide) (by decide) (by decide) (by decide)
  have b20 := copy_kept_reg bkept 20 (by decide) (by decide) (by decide) (by decide)
  have a21 := copy_kept_reg akept 21 (by decide) (by decide) (by decide) (by decide)
  have b21 := copy_kept_reg bkept 21 (by decide) (by decide) (by decide) (by decide)
  have a22 := copy_kept_reg akept 22 (by decide) (by decide) (by decide) (by decide)
  have b22 := copy_kept_reg bkept 22 (by decide) (by decide) (by decide) (by decide)
  have a28 := copy_kept_reg akept 28 (by decide) (by decide) (by decide) (by decide)
  have b28 := copy_kept_reg bkept 28 (by decide) (by decide) (by decide) (by decide)
  have p28 : ua.readReg64 (.gpr 28) = ub.readReg64 (.gpr 28) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a28.trans (ctx.trans b28.symm)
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
  obtain ⟨tailA,ta,prepA,eqA,tapc,ax0,ax1,ax2,amem,tasp,astatus,arest⟩ := prepare_second_copy_regs_trace imageA alive apc stops
  obtain ⟨tailB,tb,prepB,eqB,tbpc,bx0,bx1,bx2,bmem,tbsp,bstatus,brest⟩ := prepare_second_copy_regs_trace imageB blive bpc stops
  have eq0 : ta.readReg64 .x0 = tb.readReg64 .x0 := ax0.trans ((congrArg (fun x => x+32#64) p23).trans bx0.symm)
  have eq1 : ta.readReg64 .x1 = tb.readReg64 .x1 := ax1.trans (p20.trans bx1.symm)
  have eq2 : ta.readReg64 .x2 = tb.readReg64 .x2 := ax2.trans bx2.symm
  have eqsp : ta.sp = tb.sp := tasp.trans (psp.trans tbsp.symm)
  have eq23 := (arest 23 (by decide) (by decide) (by decide)).trans (p23.trans (brest 23 (by decide) (by decide) (by decide)).symm)
  have eq21 := (arest 21 (by decide) (by decide) (by decide)).trans (p21.trans (brest 21 (by decide) (by decide) (by decide)).symm)
  have eq22 := (arest 22 (by decide) (by decide) (by decide)).trans (p22.trans (brest 22 (by decide) (by decide) (by decide)).symm)
  have eq28 := (arest 28 (by decide) (by decide) (by decide)).trans (p28.trans (brest 28 (by decide) (by decide) (by decide)).symm)
  have tailEq : tailA = tailB := eqA.trans eqB.symm
  have ar23 : ua.readReg64 (.gpr 23) = a.readReg64 (.gpr 23) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a23
  have br23 : ub.readReg64 (.gpr 23) = b.readReg64 (.gpr 23) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using b23
  have ar20 : ua.readReg64 (.gpr 20) = a.readReg64 (.gpr 20) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using a20
  have br20 : ub.readReg64 (.gpr 20) = b.readReg64 (.gpr 20) := by
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using b20
  have aSP : ua.sp = a.sp := by simpa [Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64] using asp
  have bSP : ub.sp = b.sp := by simpa [Discv5.Copy.ARM64.kept,State.setPC,State.writeReg64] using bsp
  have savedRegs : ∀ r : BitVec 5, (r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28) → ta.readReg64 (.gpr r) = a.readReg64 (.gpr r) ∧ tb.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by
    intro r h
    have nz : r ≠ 0#5 := by rcases h with h|h|h|h <;> simp [h]
    have no : r ≠ 1#5 := by rcases h with h|h|h|h <;> simp [h]
    have nt : r ≠ 2#5 := by rcases h with h|h|h|h <;> simp [h]
    have nth : r ≠ 3#5 := by rcases h with h|h|h|h <;> simp [h]
    have nlr : r ≠ 30#5 := by rcases h with h|h|h|h <;> simp [h]
    have ha := copy_kept_reg akept r nz no nt nth
    have hb := copy_kept_reg bkept r nz no nt nth
    have ha0 : ua.readReg64 (.gpr r) = a.readReg64 (.gpr r) := by simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,nz,no,nt,nth,nlr] using ha
    have hb0 : ub.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,nz,no,nt,nth,nlr] using hb
    exact ⟨(arest r nz no nt).trans ha0,(brest r nz no nt).trans hb0⟩
  refine ⟨tailA,ta,tb,prepA,?_,eqA,tapc,tbpc,ax0.trans (congrArg (fun x => x+32#64) ar23),bx0.trans (congrArg (fun x => x+32#64) br23),ax1.trans ar20,bx1.trans br20,ax2,bx2,amem,bmem,tasp.trans aSP,tbsp.trans bSP,astatus.trans alive,bstatus.trans blive,savedRegs,?_,eq23,eq21,eq22,eq28⟩
  · rw [tailEq]; exact prepB
  · exact linked_copy_public_eq ta tb (-7128#64) (tapc.trans tbpc.symm) eqsp eq0 eq1 eq2

end Discv5.SessionPut.ARM64
