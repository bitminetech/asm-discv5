import Proofs.Discv5ShellReceiveRISCV64LinuxPreserve

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc ClockCompletion)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option maxRecDepth 13000

def timerPointer (initial : Machine) : Address := (frame initial).base + 224

def timerWords (ms : Nat) : Address × Address :=
  (BitVec.ofNat 64 (ms / 1000), BitVec.ofNat 64 (ms % 1000 * 1000000))

structure TimedPollReady (place : Placement) (initial : Machine) (original : Registers)
    (deadline : UInt64) (clock : ClockCompletion) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 26)
  arguments : Arguments initial state.registers
  delay : state.registers .s5 = BitVec.ofNat 64 (requestedMillis deadline clock)
  pointer : state.registers .a2 = timerPointer initial
  seconds : WordAt place state.machine (timerPointer initial) (timerWords (requestedMillis deadline clock)).1
  nanoseconds : WordAt place state.machine (timerPointer initial + 8) (timerWords (requestedMillis deadline clock)).2
  saved : SavedFrame place initial state.machine original
  traceBound : state.trace.length ≤ 44
  effects : state.effects = [.clock clock]

theorem timedPollReady {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {clock : ClockCompletion}
    {state : RunState} (entry : Entry place table socket deadline initial)
    (ready : DelayReady place initial original deadline clock state) :
    ∃ next, TimedPollReady place initial original deadline clock next := by
  let base := pc initial
  let ms := requestedMillis deadline clock
  have fit := waitFits deadline clock
  let s16 := state
  have r16 : Reached place initial s16 (sitePC base 16) := ready.reached
  have zero16 : s16.registers .zero = 0#64 := (Option.some.inj (ready.reached.regs .zero)).symm
  have stack16 : s16.registers .stack = wrapperStack initial := ready.arguments.stack
  have edge16 : nextPC base 16 s16.registers = sitePC base 17 := by
    change (base + 40#64) + 2#64 = base + 42#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s17, e17⟩ := continueAt entry 16 r16
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge16
  have stack17 : s17.registers .stack = wrapperStack initial :=
    (congrFun e17.registers .stack).trans stack16
  have mem17 : s17.machine.mem = s16.machine.mem := e17.memory
  have edge17 : nextPC base 17 s17.registers = sitePC base 18 := by
    change (base + 42#64) + 4#64 = base + 46#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s18, e18⟩ := continueAt entry 17 e17.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge17
  have stack18 : s18.registers .stack = wrapperStack initial :=
    (congrFun e18.registers .stack).trans stack17
  have mem18 : s18.machine.mem = s17.machine.mem := e18.memory
  have denom18 : ArithmeticReady (operation 18) s18.registers := by
    change s18.registers .t2 = 1000#64
    rw [e18.registers, e17.registers]
    change s16.registers .zero + 1000#64 = 1000#64
    rw [zero16, BitVec.zero_add]
  have edge18 : nextPC base 18 s18.registers = sitePC base 19 := by
    change (base + 46#64) + 4#64 = base + 50#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s19, e19⟩ := continueAt entry 18 e18.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) denom18 (by intro h; cases h) edge18
  have stack19 : s19.registers .stack = wrapperStack initial :=
    (congrFun e19.registers .stack).trans stack18
  have mem19 : s19.machine.mem = s18.machine.mem := e19.memory
  have denom19 : ArithmeticReady (operation 19) s19.registers := by
    change s19.registers .t2 = 1000#64
    rw [e19.registers, e18.registers, e17.registers]
    change s16.registers .zero + 1000#64 = 1000#64
    rw [zero16, BitVec.zero_add]
  have edge19 : nextPC base 19 s19.registers = sitePC base 20 := by
    change (base + 50#64) + 4#64 = base + 54#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s20, e20⟩ := continueAt entry 19 e19.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) denom19 (by intro h; cases h) edge19
  have stack20 : s20.registers .stack = wrapperStack initial :=
    (congrFun e20.registers .stack).trans stack19
  have mem20 : s20.machine.mem = s19.machine.mem := e20.memory
  have edge20 : nextPC base 20 s20.registers = sitePC base 21 := by
    change (base + 54#64) + 4#64 = base + 58#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s21, e21⟩ := continueAt entry 20 e20.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge20
  have stack21 : s21.registers .stack = wrapperStack initial :=
    (congrFun e21.registers .stack).trans stack20
  have mem21 : s21.machine.mem = s20.machine.mem := e21.memory
  have edge21 : nextPC base 21 s21.registers = sitePC base 22 := by
    change (base + 58#64) + 4#64 = base + 62#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s22, e22⟩ := continueAt entry 21 e21.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge21
  have stack22 : s22.registers .stack = wrapperStack initial :=
    (congrFun e22.registers .stack).trans stack21
  have mem22 : s22.machine.mem = s21.machine.mem := e22.memory
  have edge22 : nextPC base 22 s22.registers = sitePC base 23 := by
    change (base + 62#64) + 4#64 = base + 66#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s23, e23⟩ := continueAt entry 22 e22.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge22
  have stack23 : s23.registers .stack = wrapperStack initial :=
    (congrFun e23.registers .stack).trans stack22
  have mem23 : s23.machine.mem = s22.machine.mem := e23.memory
  have edge23 : nextPC base 23 s23.registers = sitePC base 24 := by
    change (base + 66#64) + 2#64 = base + 68#64
    rw [BitVec.add_assoc]
    rfl
  have store23 : StoreGranted initial ((operation 23).writeAddress s23.registers) := by
    change StoreGranted initial (some (s23.registers .stack + 208#64, 8))
    rw [stack23, frameOffset]
    exact frameStoreGrant entry (offset := 224) (by simp) (by decide) (by decide)
  obtain ⟨s24, e24⟩ := continueAt entry 23 e23.reached
    (by intro h; cases h) rfl (noLoad initial) store23 True.intro (by intro h; cases h) edge23
  have stack24 : s24.registers .stack = wrapperStack initial :=
    (congrFun e24.registers .stack).trans stack23
  have edge24 : nextPC base 24 s24.registers = sitePC base 25 := by
    change (base + 68#64) + 2#64 = base + 70#64
    rw [BitVec.add_assoc]
    rfl
  have store24 : StoreGranted initial ((operation 24).writeAddress s24.registers) := by
    change StoreGranted initial (some (s24.registers .stack + 216#64, 8))
    rw [stack24, frameOffset]
    exact frameStoreGrant entry (offset := 232) (by simp) (by decide) (by decide)
  obtain ⟨s25, e25⟩ := continueAt entry 24 e24.reached
    (by intro h; cases h) rfl (noLoad initial) store24 True.intro (by intro h; cases h) edge24
  have edge25 : nextPC base 25 s25.registers = sitePC base 26 := by
    change (base + 70#64) + 2#64 = base + 72#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s26, e26⟩ := continueAt entry 25 e25.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge25
  have mem26 : s26.machine.mem = s25.machine.mem := e26.memory
  have value23 : s23.registers .t3 = (timerWords ms).1 := by
    rw [e23.registers, e22.registers, e21.registers, e20.registers, e19.registers, e18.registers, e17.registers]
    change BitVec.ofNat 64 ((s16.registers .t1).toNat / 1000) = _
    rw [ready.remaining]
    exact congrArg (BitVec.ofNat 64) (waitSeconds ms fit)
  have mem24 : s24.machine.mem =
      (writeRAM s23.machine (place.backing ((frame initial).base + 224#64)) 8 (timerWords ms).1).mem := by
    rw [e24.memory]
    change (writeRAM s23.machine (place.backing (s23.registers .stack + 208#64)) 8
      (s23.registers .t3)).mem = _
    rw [stack23, frameOffset, value23]
    rfl
  have value24 : s24.registers .t4 = (timerWords ms).2 := by
    rw [e24.registers, e23.registers, e22.registers, e21.registers, e20.registers, e19.registers, e18.registers, e17.registers]
    change BitVec.ofNat 64 ((s16.registers .t1).toNat % 1000) * ((244#20 ++ 0#12).signExtend 64 + 576#64) = _
    rw [ready.remaining]
    exact waitNanos ms fit
  have mem25 : s25.machine.mem =
      (writeRAM s24.machine (place.backing ((frame initial).base + 232#64)) 8 (timerWords ms).2).mem := by
    rw [e25.memory]
    change (writeRAM s24.machine (place.backing (s24.registers .stack + 216#64)) 8
      (s24.registers .t4)).mem = _
    rw [stack24, frameOffset, value24]
    rfl
  have earlierMemory := mem23.trans (mem22.trans (mem21.trans (mem20.trans
    (mem19.trans (mem18.trans mem17)))))
  have savedSec := (ready.saved.sameMemory earlierMemory).storeScratch entry
    (offset := 224) (width := 8) (by simp) (by decide) (by decide) (by decide) mem24
  have savedNs := savedSec.storeScratch entry (offset := 232) (width := 8)
    (by simp) (by decide) (by decide) (by decide) mem25
  have seconds : WordAt place s24.machine (timerPointer initial) (timerWords ms).1 :=
    writeWord entry (frameStoreGrant entry (offset := 224) (by simp) (by decide) (by decide)) mem24
  have secondsStill := seconds.transfer (frameStoreSeparate entry (left := 224) (right := 232)
    (w1 := 8) (w2 := 8) (by simp) (by decide) (by decide) (by decide) (by decide) mem25)
  have nanos : WordAt place s25.machine (timerPointer initial + 8) (timerWords ms).2 := by
    unfold timerPointer
    change WordAt place s25.machine ((frame initial).base + 224#64 + 8#64) (timerWords ms).2
    rw [BitVec.add_assoc]
    exact writeWord entry (frameStoreGrant entry (offset := 232) (by simp) (by decide) (by decide)) mem25
  refine ⟨s26, e26.reached, ?_, ?_, ?_, secondsStill.sameMemory mem26, nanos.sameMemory mem26,
    savedNs.sameMemory mem26, ?_, ?_⟩
  · rw [e26.registers, e25.registers, e24.registers, e23.registers, e22.registers, e21.registers, e20.registers, e19.registers, e18.registers, e17.registers]
    exact argsOfUnchanged ready.arguments rfl rfl rfl rfl
  · rw [e26.registers, e25.registers, e24.registers, e23.registers, e22.registers, e21.registers, e20.registers, e19.registers, e18.registers, e17.registers]
    change s16.registers .zero + s16.registers .t1 = _
    rw [zero16, BitVec.zero_add]
    exact ready.remaining
  · rw [e26.registers]
    change s25.registers .stack + 208#64 = _
    have stack25 : s25.registers .stack = wrapperStack initial :=
      (congrFun e25.registers .stack).trans stack24
    rw [stack25, frameOffset]
    rfl
  · rw [e26.trace, e25.trace, e24.trace, e23.trace, e22.trace, e21.trace, e20.trace, e19.trace, e18.trace, e17.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have bound : s16.trace.length ≤ 34 := ready.traceBound
    omega
  · rw [e26.effects, e25.effects, e24.effects, e23.effects, e22.effects, e21.effects, e20.effects, e19.effects, e18.effects, e17.effects]
    exact ready.effects

end Discv5.ShellReceive.RISCV64.Linux
