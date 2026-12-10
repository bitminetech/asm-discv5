import Proofs.Discv5SessionPutARM64SetupTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
theorem select_after_find_public_facts {base stop : Address} {a b : State}
    {aslots bslots : Nat → Discv5.SessionFind.Slot}
    (ha : SelectReady base stop a aslots) (hb : SelectReady base stop b bslots)
    (result : a.readReg64 .x0 = b.readReg64 .x0)
    (ctx : a.readReg64 .x0 = 0#64 → a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28))
    (table : a.readReg64 .x0 = 0#64 → a.mem.read64 (a.readReg64 (.gpr 28)+8#64) = b.mem.read64 (b.readReg64 (.gpr 28)+8#64))
    (markers : a.readReg64 .x0 = 0#64 → ∀ i < 256, (aslots i).marker = (bslots i).marker) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (35 : Site) ∧ tb.pc = sitePC base (35 : Site) ∧
      ta.readReg64 (.gpr 23) = tb.readReg64 (.gpr 23) ∧
      ta.readReg64 (.gpr 23) = (if a.readReg64 .x0 = 0#64 then
        scanSlot (a.mem.read64 (a.readReg64 (.gpr 28)+8#64)+0x30db0#64) (chooseFreeOrOldest aslots 256 0 0) else a.readReg64 .x0) ∧
      tb.readReg64 (.gpr 23) = (if b.readReg64 .x0 = 0#64 then
        scanSlot (b.mem.read64 (b.readReg64 (.gpr 28)+8#64)+0x30db0#64) (chooseFreeOrOldest bslots 256 0 0) else b.readReg64 .x0) ∧
      ta.mem = a.mem ∧ tb.mem = b.mem ∧ ta.status = a.status ∧ tb.status = b.status ∧ ta.sp = a.sp ∧ tb.sp = b.sp ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 23#5 → r ≠ 24#5 → r ≠ 25#5 →
        ta.readReg64 (.gpr r) = a.readReg64 (.gpr r) ∧ tb.readReg64 (.gpr r) = b.readReg64 (.gpr r)) := by
  obtain ⟨trace,ta,run,eq,tpc,ta23,am,ast,asp,akept⟩ := select_after_find_trace aslots ha.loaded ha.running ha.pc ha.stops ha.scratchRead ha.readable ha.values
  obtain ⟨other,tb,run2,eq2,upc,tb23,bm,bst,bsp,bkept⟩ := select_after_find_trace bslots hb.loaded hb.running hb.pc hb.stops hb.scratchRead hb.readable hb.values
  have same : trace = other := by
    rw [eq,eq2,← result]
    by_cases missing : a.readReg64 .x0 = 0#64
    · simp only [if_pos missing]
      rw [table missing,ctx missing,scanEvents_marker_only_bounded base (b.mem.read64 (b.readReg64 (.gpr 28)+8#64)+0x30db0#64) aslots bslots (markers missing) 255 0 0 (by decide) (by decide)]
    · simp only [if_neg missing]
  refine ⟨trace,ta,tb,run,?_,tpc,upc,?_,ta23,tb23,am,bm,ast,bst,asp,bsp,?_⟩
  · rw [same]; exact run2
  · rw [ta23,tb23,← result]
    by_cases missing : a.readReg64 .x0 = 0#64
    · simp only [if_pos missing]
      rw [table missing,choose_marker_only_bounded aslots bslots (markers missing) 256 0 0 (by decide) (by decide)]
    · simp only [if_neg missing]
  · intro r h9 h10 h23 h24 h25
    exact ⟨akept r h9 h10 h23 h24 h25, bkept r h9 h10 h23 h24 h25⟩

end Discv5.SessionPut.ARM64
