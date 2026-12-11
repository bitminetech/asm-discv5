import Proofs.Discv5ShellSendRISCV64LinuxSyscall

namespace Discv5.ShellSend.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ShellSockaddr (Layout)

structure CheckedCompletion (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (rf : Registers) (socket : Socket) (payload : List UInt8) (layout : Layout) (state : RunState) : Prop where
  event : EventReady place completion initial action rf state completion.error.toBitVec
  count : state.trace.length ≤ 72
  effects : state.effects =
    [⟨expectedCall initial socket payload layout, payload, (List.range layout.length).map layout.byte, completion⟩]

theorem finishCompletion {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {payload : List UInt8} {layout : Layout} {initial : Machine}
    {completion : Completion} {rf : Registers} {state : RunState}
    (entry : Entry place table socket action initial)
    (sent : Sent place completion initial action rf socket payload layout state)
    (admitted : completion.Valid .linux ⟨socket.descriptor, socket.identity,
      (List.range layout.length).map layout.byte, payload⟩)
    (bounded : payload.length ≤ 1280) :
    ∃ after, CheckedCompletion place completion initial action rf socket payload layout after ∧
      after.trace = state.trace ++ nativePlan initial (if completion.error = 0 then [34,35,36,37] else [34,35,36,38,39]) := by
  let base := pc initial
  have edge34 : nextPC base 34 state.registers = sitePC base 35 := by
    change base + 92#64 + 2#64 = base + 94#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s35, e35⟩ := continueAt entry 34 sent.reached (by decide) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (34 : Slot) ≠ 49) h |>.elim) edge34
  have edge35 : nextPC base 35 s35.registers = sitePC base 36 := by
    change base + 94#64 + 2#64 = base + 96#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s36, e36⟩ := continueAt entry 35 e35.reached (by decide) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (35 : Slot) ≠ 49) h |>.elim) edge35
  have boundary : s36.registers .t6 = negativeErrnoBoundary := by
    rw [e36.registers, e35.registers]
    exact nativeErrnoBoundary
  have value : s36.registers .a0 = reply completion := by
    rw [e36.registers, e35.registers]
    exact sent.reply
  have memory : s36.machine.mem = state.machine.mem := e36.memory.trans e35.memory
  have effects : s36.effects = state.effects := e36.effects.trans e35.effects
  have count : s36.trace.length = state.trace.length + 2 := by
    rw [e36.trace, e35.trace]
    simp
  have seen35 := e35.plannedTrace sent.reached (by decide) rfl rfl
  have seen36 := e36.plannedTrace e35.reached (by decide) rfl rfl
  cases completion with
  | accepted length =>
    have lengthBound : length ≤ 1280 := Nat.le_trans admitted bounded
    have edge36 : nextPC base 36 s36.registers = sitePC base 37 := by
      change (if (s36.registers .t6).toNat ≤ (s36.registers .a0).toNat
        then base + 96#64 + 6#64 else base + 96#64 + 4#64) = base + 100#64
      rw [boundary, value, if_neg (Nat.not_le.mpr (acceptedBelowBoundary lengthBound)), BitVec.add_assoc]
      rfl
    obtain ⟨s37, e37⟩ := continueAt entry 36 e36.reached (by decide) rfl
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (36 : Slot) ≠ 49) h |>.elim) edge36
    have edge37 : nextPC base 37 s37.registers = sitePC base 40 := by
      change base + 100#64 + 10#64 = base + 110#64
      rw [BitVec.add_assoc]
      rfl
    obtain ⟨s40, e40⟩ := continueAt entry 37 e37.reached (by decide) rfl
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (37 : Slot) ≠ 49) h |>.elim) edge37
    have finalMemory : s40.machine.mem = state.machine.mem := e40.memory.trans (e37.memory.trans memory)
    refine ⟨s40, ⟨⟨e40.reached, ?_, (fun i => (sent.frame i).sameMemory finalMemory),
      sent.size.sameMemory finalMemory, sent.kind.sameMemory finalMemory, sent.clean.sameMemory finalMemory⟩,
      ?_, e40.effects.trans (e37.effects.trans (effects.trans sent.effects))⟩, ?_⟩
    · rw [e40.registers, e37.registers, e36.registers, e35.registers]
      exact sent.stack
    · rw [e40.trace, e37.trace, List.length_append, List.length_append, count]
      simp only [List.length_cons, List.length_nil]
      have := sent.count
      omega
    · rw [e40.plannedTrace e37.reached (by decide) rfl rfl,
        e37.plannedTrace e36.reached (by decide) rfl rfl, seen36, seen35]
      simp only [Completion.error, if_true, nativePlan, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_assoc]
  | rejected errno =>
    have valid : 0 < errno.toNat ∧ errno.toNat ≤ 4095 := admitted
    have edge36 : nextPC base 36 s36.registers = sitePC base 38 := by
      change (if (s36.registers .t6).toNat ≤ (s36.registers .a0).toNat
        then base + 96#64 + 6#64 else base + 96#64 + 4#64) = base + 102#64
      rw [boundary, value, if_pos (rejectedAboveBoundary valid.1 valid.2), BitVec.add_assoc]
      rfl
    obtain ⟨s38, e38⟩ := continueAt entry 36 e36.reached (by decide) rfl
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (36 : Slot) ≠ 49) h |>.elim) edge36
    have edge38 : nextPC base 38 s38.registers = sitePC base 39 := by
      change base + 102#64 + 4#64 = base + 106#64
      rw [BitVec.add_assoc]
      rfl
    obtain ⟨s39, e39⟩ := continueAt entry 38 e38.reached (by decide) rfl
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (38 : Slot) ≠ 49) h |>.elim) edge38
    have stack : s39.registers .stack = (frame initial).base := by
      rw [e39.registers, e38.registers, e36.registers, e35.registers]
      exact sent.stack
    have event : s39.registers .s3 = eventAddress initial := by
      rw [e39.registers, e38.registers, e36.registers, e35.registers]
      exact sent.event
    have errnoValue : s39.registers .s4 = (Completion.rejected errno).error.toBitVec := by
      rw [e39.registers]
      change s38.registers .zero - s38.registers .a0 = _
      have zero : s38.registers .zero = 0#64 := (Option.some.inj (e38.reached.regs .zero)).symm
      rw [zero, BitVec.zero_sub, e38.registers]
      change -(s36.registers .a0) = _
      rw [value, negateReply]
      exact (BitVec.ofNat_toNat 64 errno.toBitVec).symm
    have saved : s39.machine.mem = state.machine.mem := e39.memory.trans (e38.memory.trans memory)
    obtain ⟨after, ready, finalCount, finalEffects, seen39⟩ := writeEventError entry e39.reached stack event errnoValue
      (fun i => (sent.frame i).sameMemory saved) (sent.size.sameMemory saved) (sent.kind.sameMemory saved)
    refine ⟨after, ⟨ready, ?_, finalEffects.trans (e39.effects.trans (e38.effects.trans (effects.trans sent.effects)))⟩, ?_⟩
    · rw [finalCount, e39.trace, e38.trace, List.length_append, List.length_append, count]
      simp only [List.length_cons, List.length_nil]
      have := sent.count
      omega
    · have nonzero : (Completion.rejected errno).error ≠ 0 := by
        intro zero
        have eq := congrArg UInt64.toNat zero
        change errno.toNat % (2^64) = 0 at eq
        rw [Nat.mod_eq_of_lt (by have := valid.2; omega)] at eq
        have := valid.1
        omega
      rw [if_neg nonzero, seen39, e39.plannedTrace e38.reached (by decide) rfl rfl,
        e38.plannedTrace e36.reached (by decide) rfl rfl, seen36, seen35]
      simp only [nativePlan, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]

end Discv5.ShellSend.RISCV64.Linux
