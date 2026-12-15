import Proofs.Discv5ShellReceiveMacOSX86Poll
import Proofs.Discv5ShellReceiveMacOSX86Timer

import Std.Tactic.BVDecide
namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def pairFlagLoad : Instr := ⟨.movx .zero .d .w .r14 (.mem (atStack 158)), 9⟩
def timerFlagCompare : Instr := ⟨.bin .cmp .w (.mem (atStack 166)) (.imm 1), 9⟩

theorem pair_flags_decode :
    ((linkedSites.drop 71).take 5).map Prod.snd =
      [pairFlagLoad, ⟨.bin .test .d (.reg .r14) (.reg .r14), 3⟩, ⟨.jcc .ne 184, 6⟩,
       timerFlagCompare, ⟨.jcc .e 169, 6⟩] := by decide +kernel

theorem pair_flag_load (s : Cpu) (live : s.ms = none) :
    step pairFlagLoad s =
      {s with rip := s.rip + 9
              regs := {s.regs with r14 := Value.trunc .w (s.mem.readSize .w (s.regs.rsp + 158))}} := by
  simp [pairFlagLoad, step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.readOperand,
    Cpu.readMem, Regs.set, Regs.get, Value.writeView, Value.trunc, atStack, Ea.addr, Ea.offset,
    Size.mask, Value.zext]
  generalize s.mem.readSize .w (s.regs.rsp + 158#64) = x
  rw [BitVec.and_assoc]
  rfl

set_option maxRecDepth 4096 in
theorem timer_flag_compare (s : Cpu) (live : s.ms = none) :
    Cc.e.eval (step timerFlagCompare s).flags =
      decide (Value.trunc .w (s.mem.readSize .w (s.regs.rsp + 166)) = 1) := by
  simp [timerFlagCompare, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, atStack, Ea.addr, Ea.offset, Regs.get, Cc.eval,
    Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask]
  generalize s.mem.readSize .w (s.regs.rsp + 166#64) = x
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rw [BitVec.and_assoc, BitVec.and_self]
  have numeric :
      (((x.toNat + 2^64 - 1) % 2^64) &&& (2^16 - 1) = 0) ↔
        x.toNat &&& (2^16 - 1) = 1 := by
    simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^16 ∣ 2^64)]
    omega
  have sum : 2^64 - 1 % 2^64 + x.toNat = x.toNat + 2^64 - 1 := by omega
  constructor <;> intro h <;> apply BitVec.eq_of_toNat_eq
  · have natural := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, sum] at natural ⊢
    exact numeric.mp natural
  · have natural := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, sum] at natural ⊢
    exact numeric.mpr natural

/-- A socket return skips the timer comparison. When the socket has no
revents, only the exact POLLIN timer word skips the fallback. -/
def pairFlagsRun (s : Cpu) : Cpu :=
  let loaded := step pairFlagLoad s
  let tested := step ⟨.bin .test .d (.reg .r14) (.reg .r14), 3⟩ loaded
  let branched := step ⟨.jcc .ne 184, 6⟩ tested
  if Value.isZero .d loaded.regs.r14 then
    step ⟨.jcc .e 169, 6⟩ (step timerFlagCompare branched)
  else branched

theorem pair_flags_route (s : Cpu) (live : s.ms = none)
    (common : canonical (s.rip + 202) = true) :
    let socket := Value.trunc .w (s.mem.readSize .w (s.regs.rsp + 158))
    let queue := Value.trunc .w (s.mem.readSize .w (s.regs.rsp + 166))
    (pairFlagsRun s).rip =
      if Value.isZero .d socket && queue != 1 then s.rip + 33 else s.rip + 202 := by
  unfold pairFlagsRun
  rw [pair_flag_load _ live]
  let loaded : Cpu := {s with
    rip := s.rip + 9
    regs := {s.regs with r14 := Value.trunc .w (s.mem.readSize .w (s.regs.rsp + 158))}}
  change (let tested := step ⟨.bin .test .d (.reg .r14) (.reg .r14), 3⟩ loaded
    let branched := step ⟨.jcc .ne 184, 6⟩ tested
    if Value.isZero .d loaded.regs.r14 then
      step ⟨.jcc .e 169, 6⟩ (step timerFlagCompare branched)
    else branched).rip = _
  have ready : Cc.ne.eval (testRet loaded .d .r14 3).flags = !(Value.isZero .d loaded.regs.r14) := by
    simp [testRet, Regs.get, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc,
      BitVec.and_assoc]
  rw [test_retired loaded _ _ _ (show loaded.ms = none from live)]
  dsimp only
  rw [step_jcc (s := testRet loaded .d .r14 3) (len := 6) .ne 184 (show (testRet loaded .d .r14 3).ms = none from live) (by
    intro _
    change canonical (s.rip + 9 + 3 + 6 + 184) = true
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using common), ready]
  cases socket : Value.isZero .d loaded.regs.r14
  · simp only [ Bool.not_false, if_true, Bool.false_eq_true, if_false, Bool.false_and]
    change s.rip + 9 + 3 + 6 + 184 = s.rip + 202
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  · simp only [ Bool.not_true, Bool.false_eq_true, if_false, if_true, Bool.true_and]
    let next := (testRet loaded .d .r14 3).setRip (s.rip + 18)
    change (step ⟨.jcc .e 169, 6⟩ (step timerFlagCompare
      ((testRet loaded .d .r14 3).setRip (s.rip + 9 + 3 + 6)))).rip = _
    have firstRip : s.rip + 9 + 3 + 6 = s.rip + 18 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rfl
    rw [firstRip]
    change (step ⟨.jcc .e 169, 6⟩ (step timerFlagCompare next)).rip = _
    have nextLive : next.ms = none := live
    have compareLive := show (step timerFlagCompare next).ms = none by
      simp [timerFlagCompare, step, Cpu.stopped, nextLive, wellFormed2, Operand.isMem,
        Cpu.setRip, Cpu.setFlags, atStack]
    have comparePC : (step timerFlagCompare next).rip = s.rip + 27 := by
      have jump : next.rip = s.rip + 18 := rfl
      simp only [timerFlagCompare, step, Cpu.stopped, nextLive, Option.isSome_none, Bool.false_eq_true,
        if_false, wellFormed2, Operand.isMem, atStack, Cpu.setRip, Cpu.setFlags, jump,
        BitVec.add_assoc, BitVec.reduceAdd]
      rfl
    rw [step_jcc (s := step timerFlagCompare next) (len := 6) .e 169 compareLive (by
      intro _
      rw [comparePC]
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using common)]
    simp only [timer_flag_compare next nextLive, comparePC]
    by_cases equal : Value.trunc .w (s.mem.readSize .w (s.regs.rsp + 166)) = 1
    <;> simp [next, loaded, testRet, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.ShellReceive.MacOS.X86_64
