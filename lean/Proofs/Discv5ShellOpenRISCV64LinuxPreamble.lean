import Proofs.Discv5ShellOpenRISCV64LinuxRun
import Proofs.Discv5ShellOpenRISCV64LinuxSurface

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

theorem noLoad (initial : Machine) : LoadGranted initial none := by
  intro _ impossible
  contradiction

theorem noStore (initial : Machine) : StoreGranted initial none := by
  intro _ _ impossible
  contradiction

def savedRegister : Fin 7 → GPR
  | ⟨0, _⟩ => .ra
  | ⟨1, _⟩ => .s1
  | ⟨2, _⟩ => .s2
  | ⟨3, _⟩ => .s3
  | ⟨4, _⟩ => .s4
  | ⟨5, _⟩ => .s5
  | ⟨6, _⟩ => .s6

def SavedFrame (place : Placement) (initial active : Machine) (rf : Registers) : Prop :=
  ∀ i : Fin 7,
    WordAt place active ((frame initial).base + BitVec.ofNat 64 (8 * i.val)) (rf (savedRegister i))

structure Handoff (ep : UDPEndpoint) (c : Exchange) (place : Placement) (initial : Machine) (rf : Registers) (state : RunState) : Prop where
  reached : Reached ep c place initial state (sitePC (pc initial) 11)
  stack : state.registers .stack = localBase initial
  source : state.registers .s1 = (input initial).base
  context : state.registers .s2 = (context initial).base
  event : state.registers .s3 = (eventStorage initial).base
  saved : SavedFrame place initial state.machine rf
  tail : Tail place initial state.machine
  traceLength : state.trace.length = 11
  noEffects : state.effects = []

theorem preambleReached (c : Exchange) {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial)
    (rf : Registers) (known : agrees initial rf) : ∃ state, Handoff ep c place initial rf state := by
  let base := pc initial
  let s0 := begin initial rf
  have e0 : Reached ep c place initial s0 (sitePC base 0) := by
    change Reached ep c place initial s0 (base + 0#64)
    rw [BitVec.add_zero]
    exact start known entry.initialPC
  have originalStack : rf .stack = sp initial := by
    have k := known .stack
    change initial.regs.get? .x2 = _ at k
    simp [sp, k]
  have st : (rf .stack + (-208#64)) = localBase initial := by
    rw [originalStack]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have edge0 : nextPC base 0 s0.registers = sitePC base 1 := by
    change base + 0#64 + 2#64 = base + 2#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s1, e1⟩ := continueAt entry 0 e0
    (by intro impossible; cases impossible) rfl (noLoad initial) (noStore initial) True.intro (by intro impossible; cases impossible) edge0
  have stack1 : s1.registers .stack = localBase initial := by
    rw [e1.registers]
    exact st
  have edge1 : nextPC base 1 s1.registers = sitePC base 2 := by
    change base + 2#64 + 2#64 = base + 4#64
    rw [BitVec.add_assoc]
    rfl
  have grant1 : StoreGranted initial ((operation 1).writeAddress s1.registers) := by
    change StoreGranted initial (some (s1.registers .stack + 0#64, 8))
    rw [stack1]
    exact frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)
  obtain ⟨s2, e2⟩ := continueAt entry 1 e1.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) grant1 True.intro (by intro impossible; cases impossible) edge1 stack1
  have stack2 : s2.registers .stack = localBase initial := by
    rw [e2.registers]
    exact stack1
  have value1 : s1.registers .ra = rf .ra := by
    rw [e1.registers]
    rfl
  have mem1 : s2.machine.mem =
      (writeRAM s1.machine (place.backing ((frame initial).base + 0#64)) 8 (rf .ra)).mem := by
    rw [e2.memory]
    change (writeRAM s1.machine (place.backing (s1.registers .stack + 0#64)) 8
      (s1.registers .ra)).mem = _
    rw [stack1, value1]
    rfl
  have word1_2 : WordAt place s2.machine ((frame initial).base + 0#64) (rf .ra) :=
    writeWord entry (frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) mem1
  have edge2 : nextPC base 2 s2.registers = sitePC base 3 := by
    change base + 4#64 + 2#64 = base + 6#64
    rw [BitVec.add_assoc]
    rfl
  have grant2 : StoreGranted initial ((operation 2).writeAddress s2.registers) := by
    change StoreGranted initial (some (s2.registers .stack + 8#64, 8))
    rw [stack2]
    exact frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)
  obtain ⟨s3, e3⟩ := continueAt entry 2 e2.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) grant2 True.intro (by intro impossible; cases impossible) edge2 stack2
  have stack3 : s3.registers .stack = localBase initial := by
    rw [e3.registers]
    exact stack2
  have value2 : s2.registers .s1 = rf .s1 := by
    rw [e2.registers, e1.registers]
    rfl
  have mem2 : s3.machine.mem =
      (writeRAM s2.machine (place.backing ((frame initial).base + 8#64)) 8 (rf .s1)).mem := by
    rw [e3.memory]
    change (writeRAM s2.machine (place.backing (s2.registers .stack + 8#64)) 8
      (s2.registers .s1)).mem = _
    rw [stack2, value2]
    rfl
  have word2_3 : WordAt place s3.machine ((frame initial).base + 8#64) (rf .s1) :=
    writeWord entry (frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)) mem2
  have word1_3 : WordAt place s3.machine ((frame initial).base + 0#64) (rf .ra) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide))
      word1_2 ((frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 0) (right := 8) (by decide) (by decide) (by decide))
      mem2
  have edge3 : nextPC base 3 s3.registers = sitePC base 4 := by
    change base + 6#64 + 2#64 = base + 8#64
    rw [BitVec.add_assoc]
    rfl
  have grant3 : StoreGranted initial ((operation 3).writeAddress s3.registers) := by
    change StoreGranted initial (some (s3.registers .stack + 16#64, 8))
    rw [stack3]
    exact frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide)
  obtain ⟨s4, e4⟩ := continueAt entry 3 e3.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) grant3 True.intro (by intro impossible; cases impossible) edge3 stack3
  have stack4 : s4.registers .stack = localBase initial := by
    rw [e4.registers]
    exact stack3
  have value3 : s3.registers .s2 = rf .s2 := by
    rw [e3.registers, e2.registers, e1.registers]
    rfl
  have mem3 : s4.machine.mem =
      (writeRAM s3.machine (place.backing ((frame initial).base + 16#64)) 8 (rf .s2)).mem := by
    rw [e4.memory]
    change (writeRAM s3.machine (place.backing (s3.registers .stack + 16#64)) 8
      (s3.registers .s2)).mem = _
    rw [stack3, value3]
    rfl
  have word3_4 : WordAt place s4.machine ((frame initial).base + 16#64) (rf .s2) :=
    writeWord entry (frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide)) mem3
  have word1_4 : WordAt place s4.machine ((frame initial).base + 0#64) (rf .ra) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide))
      word1_3 ((frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 0) (right := 16) (by decide) (by decide) (by decide))
      mem3
  have word2_4 : WordAt place s4.machine ((frame initial).base + 8#64) (rf .s1) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide))
      word2_3 ((frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 8) (right := 16) (by decide) (by decide) (by decide))
      mem3
  have edge4 : nextPC base 4 s4.registers = sitePC base 5 := by
    change base + 8#64 + 2#64 = base + 10#64
    rw [BitVec.add_assoc]
    rfl
  have grant4 : StoreGranted initial ((operation 4).writeAddress s4.registers) := by
    change StoreGranted initial (some (s4.registers .stack + 24#64, 8))
    rw [stack4]
    exact frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide)
  obtain ⟨s5, e5⟩ := continueAt entry 4 e4.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) grant4 True.intro (by intro impossible; cases impossible) edge4 stack4
  have stack5 : s5.registers .stack = localBase initial := by
    rw [e5.registers]
    exact stack4
  have value4 : s4.registers .s3 = rf .s3 := by
    rw [e4.registers, e3.registers, e2.registers, e1.registers]
    rfl
  have mem4 : s5.machine.mem =
      (writeRAM s4.machine (place.backing ((frame initial).base + 24#64)) 8 (rf .s3)).mem := by
    rw [e5.memory]
    change (writeRAM s4.machine (place.backing (s4.registers .stack + 24#64)) 8
      (s4.registers .s3)).mem = _
    rw [stack4, value4]
    rfl
  have word4_5 : WordAt place s5.machine ((frame initial).base + 24#64) (rf .s3) :=
    writeWord entry (frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide)) mem4
  have word1_5 : WordAt place s5.machine ((frame initial).base + 0#64) (rf .ra) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide))
      word1_4 ((frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 0) (right := 24) (by decide) (by decide) (by decide))
      mem4
  have word2_5 : WordAt place s5.machine ((frame initial).base + 8#64) (rf .s1) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide))
      word2_4 ((frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 8) (right := 24) (by decide) (by decide) (by decide))
      mem4
  have word3_5 : WordAt place s5.machine ((frame initial).base + 16#64) (rf .s2) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide))
      word3_4 ((frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 16) (right := 24) (by decide) (by decide) (by decide))
      mem4
  have edge5 : nextPC base 5 s5.registers = sitePC base 6 := by
    change base + 10#64 + 2#64 = base + 12#64
    rw [BitVec.add_assoc]
    rfl
  have grant5 : StoreGranted initial ((operation 5).writeAddress s5.registers) := by
    change StoreGranted initial (some (s5.registers .stack + 32#64, 8))
    rw [stack5]
    exact frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide)
  obtain ⟨s6, e6⟩ := continueAt entry 5 e5.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) grant5 True.intro (by intro impossible; cases impossible) edge5 stack5
  have stack6 : s6.registers .stack = localBase initial := by
    rw [e6.registers]
    exact stack5
  have value5 : s5.registers .s4 = rf .s4 := by
    rw [e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    rfl
  have mem5 : s6.machine.mem =
      (writeRAM s5.machine (place.backing ((frame initial).base + 32#64)) 8 (rf .s4)).mem := by
    rw [e6.memory]
    change (writeRAM s5.machine (place.backing (s5.registers .stack + 32#64)) 8
      (s5.registers .s4)).mem = _
    rw [stack5, value5]
    rfl
  have word5_6 : WordAt place s6.machine ((frame initial).base + 32#64) (rf .s4) :=
    writeWord entry (frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide)) mem5
  have word1_6 : WordAt place s6.machine ((frame initial).base + 0#64) (rf .ra) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide))
      word1_5 ((frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 0) (right := 32) (by decide) (by decide) (by decide))
      mem5
  have word2_6 : WordAt place s6.machine ((frame initial).base + 8#64) (rf .s1) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide))
      word2_5 ((frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 8) (right := 32) (by decide) (by decide) (by decide))
      mem5
  have word3_6 : WordAt place s6.machine ((frame initial).base + 16#64) (rf .s2) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide))
      word3_5 ((frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 16) (right := 32) (by decide) (by decide) (by decide))
      mem5
  have word4_6 : WordAt place s6.machine ((frame initial).base + 24#64) (rf .s3) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide))
      word4_5 ((frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 24) (right := 32) (by decide) (by decide) (by decide))
      mem5
  have edge6 : nextPC base 6 s6.registers = sitePC base 7 := by
    change base + 12#64 + 2#64 = base + 14#64
    rw [BitVec.add_assoc]
    rfl
  have grant6 : StoreGranted initial ((operation 6).writeAddress s6.registers) := by
    change StoreGranted initial (some (s6.registers .stack + 40#64, 8))
    rw [stack6]
    exact frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide)
  obtain ⟨s7, e7⟩ := continueAt entry 6 e6.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) grant6 True.intro (by intro impossible; cases impossible) edge6 stack6
  have stack7 : s7.registers .stack = localBase initial := by
    rw [e7.registers]
    exact stack6
  have value6 : s6.registers .s5 = rf .s5 := by
    rw [e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    rfl
  have mem6 : s7.machine.mem =
      (writeRAM s6.machine (place.backing ((frame initial).base + 40#64)) 8 (rf .s5)).mem := by
    rw [e7.memory]
    change (writeRAM s6.machine (place.backing (s6.registers .stack + 40#64)) 8
      (s6.registers .s5)).mem = _
    rw [stack6, value6]
    rfl
  have word6_7 : WordAt place s7.machine ((frame initial).base + 40#64) (rf .s5) :=
    writeWord entry (frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide)) mem6
  have word1_7 : WordAt place s7.machine ((frame initial).base + 0#64) (rf .ra) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide))
      word1_6 ((frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 0) (right := 40) (by decide) (by decide) (by decide))
      mem6
  have word2_7 : WordAt place s7.machine ((frame initial).base + 8#64) (rf .s1) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide))
      word2_6 ((frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 8) (right := 40) (by decide) (by decide) (by decide))
      mem6
  have word3_7 : WordAt place s7.machine ((frame initial).base + 16#64) (rf .s2) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide))
      word3_6 ((frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 16) (right := 40) (by decide) (by decide) (by decide))
      mem6
  have word4_7 : WordAt place s7.machine ((frame initial).base + 24#64) (rf .s3) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide))
      word4_6 ((frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 24) (right := 40) (by decide) (by decide) (by decide))
      mem6
  have word5_7 : WordAt place s7.machine ((frame initial).base + 32#64) (rf .s4) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide))
      word5_6 ((frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 32) (right := 40) (by decide) (by decide) (by decide))
      mem6
  have edge7 : nextPC base 7 s7.registers = sitePC base 8 := by
    change base + 14#64 + 2#64 = base + 16#64
    rw [BitVec.add_assoc]
    rfl
  have grant7 : StoreGranted initial ((operation 7).writeAddress s7.registers) := by
    change StoreGranted initial (some (s7.registers .stack + 48#64, 8))
    rw [stack7]
    exact frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide)
  obtain ⟨s8, e8⟩ := continueAt entry 7 e7.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) grant7 True.intro (by intro impossible; cases impossible) edge7 stack7
  have stack8 : s8.registers .stack = localBase initial := by
    rw [e8.registers]
    exact stack7
  have value7 : s7.registers .s6 = rf .s6 := by
    rw [e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    rfl
  have mem7 : s8.machine.mem =
      (writeRAM s7.machine (place.backing ((frame initial).base + 48#64)) 8 (rf .s6)).mem := by
    rw [e8.memory]
    change (writeRAM s7.machine (place.backing (s7.registers .stack + 48#64)) 8
      (s7.registers .s6)).mem = _
    rw [stack7, value7]
    rfl
  have word7_8 : WordAt place s8.machine ((frame initial).base + 48#64) (rf .s6) :=
    writeWord entry (frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide)) mem7
  have word1_8 : WordAt place s8.machine ((frame initial).base + 0#64) (rf .ra) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide))
      word1_7 ((frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 0) (right := 48) (by decide) (by decide) (by decide))
      mem7
  have word2_8 : WordAt place s8.machine ((frame initial).base + 8#64) (rf .s1) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide))
      word2_7 ((frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 8) (right := 48) (by decide) (by decide) (by decide))
      mem7
  have word3_8 : WordAt place s8.machine ((frame initial).base + 16#64) (rf .s2) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide))
      word3_7 ((frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 16) (right := 48) (by decide) (by decide) (by decide))
      mem7
  have word4_8 : WordAt place s8.machine ((frame initial).base + 24#64) (rf .s3) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide))
      word4_7 ((frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 24) (right := 48) (by decide) (by decide) (by decide))
      mem7
  have word5_8 : WordAt place s8.machine ((frame initial).base + 32#64) (rf .s4) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide))
      word5_7 ((frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 32) (right := 48) (by decide) (by decide) (by decide))
      mem7
  have word6_8 : WordAt place s8.machine ((frame initial).base + 40#64) (rf .s5) :=
    WordAt.otherWrite entry (frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide))
      word6_7 ((frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide)) _ _ rfl).2
      (wordOffsetApart (frame initial).base (left := 40) (right := 48) (by decide) (by decide) (by decide))
      mem7
  have edge8 : nextPC base 8 s8.registers = sitePC base 9 := by
    change base + 16#64 + 2#64 = base + 18#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s9, e9⟩ := continueAt entry 8 e8.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) (noStore initial) True.intro (by intro impossible; cases impossible) edge8
  have stack9 : s9.registers .stack = localBase initial := by
    rw [e9.registers]
    exact stack8
  have savedMemory8 : s9.machine.mem = s8.machine.mem := e9.memory
  have edge9 : nextPC base 9 s9.registers = sitePC base 10 := by
    change base + 18#64 + 2#64 = base + 20#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s10, e10⟩ := continueAt entry 9 e9.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) (noStore initial) True.intro (by intro impossible; cases impossible) edge9
  have stack10 : s10.registers .stack = localBase initial := by
    rw [e10.registers]
    exact stack9
  have savedMemory9 : s10.machine.mem = s9.machine.mem := e10.memory
  have edge10 : nextPC base 10 s10.registers = sitePC base 11 := by
    change base + 20#64 + 2#64 = base + 22#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s11, e11⟩ := continueAt entry 10 e10.reached
    (by intro impossible; cases impossible) rfl (noLoad initial) (noStore initial) True.intro (by intro impossible; cases impossible) edge10
  have stack11 : s11.registers .stack = localBase initial := by
    rw [e11.registers]
    exact stack10
  have savedMemory10 : s11.machine.mem = s10.machine.mem := e11.memory
  have copies : rf .zero = 0#64 := (Option.some.inj (known .zero)).symm
  refine ⟨s11, e11.reached, stack11, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : s11.registers .s1 = rf .a0 := by
      rw [e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      change rf .zero + rf .a0 = rf .a0
      simp only [copies, BitVec.zero_add]
    rw [h]
    have k := known .a0
    change initial.regs.get? .x10 = some (rf .a0) at k
    simp [input, k]
  · have h : s11.registers .s2 = rf .a1 := by
      rw [e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      change rf .zero + rf .a1 = rf .a1
      simp only [copies, BitVec.zero_add]
    rw [h]
    have k := known .a1
    change initial.regs.get? .x11 = some (rf .a1) at k
    simp [context, k]
  · have h : s11.registers .s3 = rf .a2 := by
      rw [e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      change rf .zero + rf .a2 = rf .a2
      simp only [copies, BitVec.zero_add]
    rw [h]
    have k := known .a2
    change initial.regs.get? .x12 = some (rf .a2) at k
    simp [eventStorage, k]
  · intro i
    have memory := savedMemory10.trans (savedMemory9.trans savedMemory8)
    have indices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
        i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    obtain ⟨i, hi⟩ := i
    simp only at indices
    rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact word1_8.sameMemory memory
    · exact word2_8.sameMemory memory
    · exact word3_8.sameMemory memory
    · exact word4_8.sameMemory memory
    · exact word5_8.sameMemory memory
    · exact word6_8.sameMemory memory
    · exact word7_8.sameMemory memory
  · have tail1 : Tail place initial s1.machine := by
      have eq : s1.machine.mem = initial.mem := e1.memory
      intro i lo hi
      rw [eq]
    have tail2 : Tail place initial s2.machine := tail1.frameStore entry (by simp)
      (frameStoreGrant entry (offset := 0) (by simp) (by decide) (by decide))
      (region_span (entry.valid _ (by simp [writableRegions])) (offset := 0) (by change 0 + 8 ≤ 208; decide)) mem1
    have tail3 : Tail place initial s3.machine := tail2.frameStore entry (by simp)
      (frameStoreGrant entry (offset := 8) (by simp) (by decide) (by decide))
      (region_span (entry.valid _ (by simp [writableRegions])) (offset := 8) (by change 8 + 8 ≤ 208; decide)) mem2
    have tail4 : Tail place initial s4.machine := tail3.frameStore entry (by simp)
      (frameStoreGrant entry (offset := 16) (by simp) (by decide) (by decide))
      (region_span (entry.valid _ (by simp [writableRegions])) (offset := 16) (by change 16 + 8 ≤ 208; decide)) mem3
    have tail5 : Tail place initial s5.machine := tail4.frameStore entry (by simp)
      (frameStoreGrant entry (offset := 24) (by simp) (by decide) (by decide))
      (region_span (entry.valid _ (by simp [writableRegions])) (offset := 24) (by change 24 + 8 ≤ 208; decide)) mem4
    have tail6 : Tail place initial s6.machine := tail5.frameStore entry (by simp)
      (frameStoreGrant entry (offset := 32) (by simp) (by decide) (by decide))
      (region_span (entry.valid _ (by simp [writableRegions])) (offset := 32) (by change 32 + 8 ≤ 208; decide)) mem5
    have tail7 : Tail place initial s7.machine := tail6.frameStore entry (by simp)
      (frameStoreGrant entry (offset := 40) (by simp) (by decide) (by decide))
      (region_span (entry.valid _ (by simp [writableRegions])) (offset := 40) (by change 40 + 8 ≤ 208; decide)) mem6
    have tail8 : Tail place initial s8.machine := tail7.frameStore entry (by simp)
      (frameStoreGrant entry (offset := 48) (by simp) (by decide) (by decide))
      (region_span (entry.valid _ (by simp [writableRegions])) (offset := 48) (by change 48 + 8 ≤ 208; decide)) mem7
    exact tail8.same (savedMemory10.trans (savedMemory9.trans savedMemory8))
  · rw [e11.trace, e10.trace, e9.trace, e8.trace, e7.trace, e6.trace, e5.trace, e4.trace, e3.trace, e2.trace, e1.trace]
    rfl
  · rw [e11.effects, e10.effects, e9.effects, e8.effects, e7.effects, e6.effects, e5.effects, e4.effects, e3.effects, e2.effects, e1.effects]
    rfl

end Discv5.ShellOpen.RISCV64.Linux
