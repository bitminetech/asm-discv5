import Proofs.Discv5SessionPutARM64SelectReturnTrace
import Proofs.Discv5SessionPutARM64SelectionLoans
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
theorem select_first_setup_public_loans {base stop : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot}
    (ha : SelectReady base stop a aslots) (hb : SelectReady base stop b bslots)
    (result : a.readReg64 .x0 = b.readReg64 .x0)
    (ctx : a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (table : a.readReg64 .x0 = 0#64 → a.mem.read64 (a.readReg64 (.gpr 28)+8#64) = b.mem.read64 (b.readReg64 (.gpr 28)+8#64))
    (markers : a.readReg64 .x0 = 0#64 → ∀ i < 256, (aslots i).marker = (bslots i).marker)
    (sp : a.sp = b.sp) (src : a.readReg64 (.gpr 19) = b.readReg64 (.gpr 19))
    (src2 : a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (stops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      (∃ head tail, trace = head ++ tail ∧
        (∀ e ∈ head, SelectLoan base (a.mem.read64 (a.readReg64 (.gpr 28)+8#64)+0x30db0#64) (a.readReg64 (.gpr 28)+8#64) e) ∧
        (∀ e ∈ head, SelectLoan base (b.mem.read64 (b.readReg64 (.gpr 28)+8#64)+0x30db0#64) (b.readReg64 (.gpr 28)+8#64) e) ∧
        (∀ e ∈ head, ∀ addr width, e.read = some (addr,width) → a.mem.canRead addr width = true ∧ b.mem.canRead addr width = true) ∧
        head.length ≤ 2059 ∧
        tail = [⟨sitePC base (35 : Site),none,none⟩,⟨sitePC base (36 : Site),none,none⟩,⟨sitePC base (37 : Site),none,none⟩]) ∧
      ta.pc = sitePC base (38 : Site) ∧ tb.pc = sitePC base (38 : Site) ∧
      ImageLoaded base ta.mem ∧ ImageLoaded base tb.mem ∧ ta.status = .Running ∧ tb.status = .Running ∧
      ta.mem = a.mem ∧ tb.mem = b.mem ∧ ta.sp = a.sp ∧ tb.sp = b.sp ∧
      ta.readReg64 .x0 = (if a.readReg64 .x0 = 0#64 then
        scanSlot (a.mem.read64 (a.readReg64 (.gpr 28)+8#64)+0x30db0#64) (chooseFreeOrOldest aslots 256 0 0) else a.readReg64 .x0) ∧
      tb.readReg64 .x0 = (if b.readReg64 .x0 = 0#64 then
        scanSlot (b.mem.read64 (b.readReg64 (.gpr 28)+8#64)+0x30db0#64) (chooseFreeOrOldest bslots 256 0 0) else b.readReg64 .x0) ∧
      ta.readReg64 .x1 = a.readReg64 (.gpr 19) ∧ tb.readReg64 .x1 = b.readReg64 (.gpr 19) ∧
      ta.readReg64 .x2 = 32#64 ∧ tb.readReg64 .x2 = 32#64 ∧
      ta.readReg64 .x0 = ta.readReg64 (.gpr 23) ∧ tb.readReg64 .x0 = tb.readReg64 (.gpr 23) ∧
      ta.readReg64 (.gpr 20) = a.readReg64 (.gpr 20) ∧ tb.readReg64 (.gpr 20) = b.readReg64 (.gpr 20) ∧
      ta.readReg64 (.gpr 21) = a.readReg64 (.gpr 21) ∧ tb.readReg64 (.gpr 21) = b.readReg64 (.gpr 21) ∧
      ta.readReg64 (.gpr 22) = a.readReg64 (.gpr 22) ∧ tb.readReg64 (.gpr 22) = b.readReg64 (.gpr 22) ∧
      ta.readReg64 (.gpr 28) = a.readReg64 (.gpr 28) ∧ tb.readReg64 (.gpr 28) = b.readReg64 (.gpr 28) ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧ ta.readReg64 .x1 = tb.readReg64 .x1 ∧
      ta.readReg64 .x2 = tb.readReg64 .x2 ∧ ta.sp = tb.sp ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧ ta.readReg64 (.gpr 20) = tb.readReg64 (.gpr 20) ∧
      ta.readReg64 (.gpr 21) = tb.readReg64 (.gpr 21) ∧ ta.readReg64 (.gpr 22) = tb.readReg64 (.gpr 22) ∧
      ta.readReg64 (.gpr 28) = tb.readReg64 (.gpr 28) ∧
      Discv5.Copy.ARM64.PublicEq ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7112#64)))
        ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7112#64))) := by
  obtain ⟨head,ua,ub,firstA,firstB,headLen,loanA,loanB,readBoth,apc,bpc,slots,chosenA,chosenB,am,bm,ast,bst,asp,bsp,regs⟩ :=
    select_after_find_public_loans ha hb result (fun _ => ctx) table markers
  have imageA : ImageLoaded base ua.mem := am ▸ ha.loaded
  have imageB : ImageLoaded base ub.mem := bm ▸ hb.loaded
  obtain ⟨tailA,ta,pa,eqA,tapc,ax0,ax1,ax2,amem,tasp,alive,akept⟩ := prepare_first_copy_trace imageA (ast.trans ha.running) apc stops
  obtain ⟨tailB,tb,pb,eqB,tbpc,bx0,bx1,bx2,bmem,tbsp,blive,bkept⟩ := prepare_first_copy_trace imageB (bst.trans hb.running) bpc stops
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
  have a28 := (akept 28 (by decide) (by decide) (by decide)).trans (regs 28 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have b28 := (bkept 28 (by decide) (by decide) (by decide)).trans (regs 28 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have eq28 := a28.trans (ctx.trans b28.symm)
  have sameTail : tailA = tailB := eqA.trans eqB.symm
  refine ⟨head++tailA,ta,tb,firstA.append pa,?_,⟨head,tailA,rfl,loanA,loanB,readBoth,headLen,eqA⟩,tapc,tbpc,amem.symm ▸ imageA,bmem.symm ▸ imageB,alive.trans (ast.trans ha.running),blive.trans (bst.trans hb.running),amem.trans am,bmem.trans bm,tasp.trans asp,tbsp.trans bsp,ax0.trans chosenA,bx0.trans chosenB,ax1.trans a19,bx1.trans b19,ax2,bx2,ax0.trans a23.symm,bx0.trans b23.symm,a20,b20,a21,b21,a22,b22,a28,b28,eq0,eq1,eq2,eqsp,eq23,eq20,eq21,eq22,eq28,?_⟩
  · rw [sameTail]; exact firstB.append pb
  · exact linked_copy_public_eq ta tb (-7112#64) (tapc.trans tbpc.symm) eqsp eq0 eq1 eq2

end Discv5.SessionPut.ARM64
