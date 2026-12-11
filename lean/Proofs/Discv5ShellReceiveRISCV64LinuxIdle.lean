import Proofs.Discv5ShellReceiveRISCV64LinuxReturn

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option maxRecDepth 13000

def ByteAt (place : Placement) (state : Machine) (address : Address) (value : UInt8) : Prop :=
  (memoryView place state).byteAt address = value.toBitVec

def EventImage (place : Placement) (initial final : Machine) (outcome : Event) : Prop :=
  WordAt place final (eventAddress initial 0) (BitVec.ofNat 64 outcome.size) ∧
  WordAt place final (eventAddress initial 8) outcome.kind.toBitVec ∧
  match outcome with
  | .idle errno => WordAt place final (eventAddress initial 16) errno.toBitVec
  | .datagram sender bytes =>
    Discv5.ShellEndpoint.LinuxRISCV64.readEndpoint (endpointPlacement place final) final
      (endpointPointer initial) = sender ∧
    WordAt place final (eventAddress initial 48) (BitVec.ofNat 64 bytes.length) ∧
    (∀ i : Fin bytes.length, ByteAt place final (eventAddress initial (56 + i.val)) bytes[i]) ∧
    ∀ i < tailPadding bytes.length, ByteAt place final (eventAddress initial (56 + bytes.length + i)) 0

structure EventPublished (place : Placement) (initial : Machine) (original : Registers)
    (before : RunState) (event : Event) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 86)
  stack : state.registers .stack = wrapperStack initial
  saved : SavedFrame place initial state.machine original
  image : EventImage place initial state.machine event
  traceBound : state.trace.length ≤ before.trace.length + 40
  effects : state.effects = before.effects

theorem idlePublished {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before : RunState}
    {errno : UInt64} (entry : Entry place table socket deadline initial)
    (ready : Reached place initial before (sitePC (pc initial) 81))
    (args : Arguments initial before.registers) (saved : SavedFrame place initial before.machine original)
    (errorWord : before.registers .s4 = errno.toBitVec) :
    ∃ next, EventPublished place initial original before (.idle errno) next := by
  let base := pc initial
  let s81 := before
  have edge81 : nextPC base 81 s81.registers = sitePC base 82 := by
    change (base + 238#64) + 2#64 = base + 240#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s82, e82⟩ := continueAt entry 81 ready
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge81
  have edge82 : nextPC base 82 s82.registers = sitePC base 83 := by
    change (base + 240#64) + 4#64 = base + 244#64
    rw [BitVec.add_assoc]
    rfl
  have event82 : s82.registers .s3 = (eventStorage initial).base := by
    rw [e82.registers]
    exact args.event
  have store82 : StoreGranted initial ((operation 82).writeAddress s82.registers) := by
    change StoreGranted initial (some (s82.registers .s3 + 0#64, 8))
    rw [event82]
    exact eventStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)
  obtain ⟨s83, e83⟩ := continueAt entry 82 e82.reached
    (by intro h; cases h) rfl (noLoad initial) store82 True.intro (by intro h; cases h) edge82
  have value82 : s82.registers .t0 = 24 := by
    rw [e82.registers]
    change s81.registers .zero + 24#64 = _
    rw [(Option.some.inj (ready.regs .zero)).symm, BitVec.zero_add]
    rfl
  have mem83 : s83.machine.mem = (writeRAM s82.machine (place.backing (eventAddress initial 0))
      8 24).mem := by
    rw [e83.memory]
    change (writeRAM s82.machine (place.backing (s82.registers .s3 + 0#64)) 8
      (s82.registers .t0)).mem = _
    rw [event82, value82]
    rfl
  have word83 := writeWord entry (eventStoreGrant entry (offset := 0) (by simp) (by decide) (by decide)) mem83
  have edge83 : nextPC base 83 s83.registers = sitePC base 84 := by
    change (base + 244#64) + 2#64 = base + 246#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s84, e84⟩ := continueAt entry 83 e83.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge83
  have edge84 : nextPC base 84 s84.registers = sitePC base 85 := by
    change (base + 246#64) + 4#64 = base + 250#64
    rw [BitVec.add_assoc]
    rfl
  have event84 : s84.registers .s3 = (eventStorage initial).base := by
    rw [e84.registers, e83.registers, e82.registers]
    exact args.event
  have store84 : StoreGranted initial ((operation 84).writeAddress s84.registers) := by
    change StoreGranted initial (some (s84.registers .s3 + 8#64, 8))
    rw [event84]
    exact eventStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)
  obtain ⟨s85, e85⟩ := continueAt entry 84 e84.reached
    (by intro h; cases h) rfl (noLoad initial) store84 True.intro (by intro h; cases h) edge84
  have value84 : s84.registers .t0 = 8 := by
    rw [e84.registers]
    change s83.registers .zero + 8#64 = _
    rw [(Option.some.inj (e83.reached.regs .zero)).symm, BitVec.zero_add]
    rfl
  have mem85 : s85.machine.mem = (writeRAM s84.machine (place.backing (eventAddress initial 8))
      8 8).mem := by
    rw [e85.memory]
    change (writeRAM s84.machine (place.backing (s84.registers .s3 + 8#64)) 8
      (s84.registers .t0)).mem = _
    rw [event84, value84]
    rfl
  have word85 := writeWord entry (eventStoreGrant entry (offset := 8) (by simp) (by decide) (by decide)) mem85
  have edge85 : nextPC base 85 s85.registers = sitePC base 86 := by
    change (base + 250#64) + 4#64 = base + 254#64
    rw [BitVec.add_assoc]
    rfl
  have event85 : s85.registers .s3 = (eventStorage initial).base := by
    rw [e85.registers, e84.registers, e83.registers, e82.registers]
    exact args.event
  have store85 : StoreGranted initial ((operation 85).writeAddress s85.registers) := by
    change StoreGranted initial (some (s85.registers .s3 + 16#64, 8))
    rw [event85]
    exact eventStoreGrant entry (offset := 16) (by simp) (by decide) (by decide)
  obtain ⟨s86, e86⟩ := continueAt entry 85 e85.reached
    (by intro h; cases h) rfl (noLoad initial) store85 True.intro (by intro h; cases h) edge85
  have value85 : s85.registers .s4 = errno.toBitVec := by
    rw [e85.registers, e84.registers, e83.registers, e82.registers]
    exact errorWord
  have mem86 : s86.machine.mem = (writeRAM s85.machine (place.backing (eventAddress initial 16))
      8 errno.toBitVec).mem := by
    rw [e86.memory]
    change (writeRAM s85.machine (place.backing (s85.registers .s3 + 16#64)) 8
      (s85.registers .s4)).mem = _
    rw [event85, value85]
    rfl
  have word86 := writeWord entry (eventStoreGrant entry (offset := 16) (by simp) (by decide) (by decide)) mem86
  have size84 := word83.sameMemory e84.memory
  have size85 := size84.transfer (eventUnchanged entry (left := 0) (wl := 8)
    (by simp) (by decide) (by decide) (by decide) (by decide) mem85)
  have size86 := size85.transfer (eventUnchanged entry (left := 0) (wl := 8)
    (by simp) (by decide) (by decide) (by decide) (by decide) mem86)
  have kind86 := word85.transfer (eventUnchanged entry (left := 8) (wl := 8)
    (by simp) (by decide) (by decide) (by decide) (by decide) mem86)
  have saved83 := (saved.sameMemory e82.memory).storeEvent entry
    (by simp) (by decide) (by decide) mem83
  have saved85 := (saved83.sameMemory e84.memory).storeEvent entry
    (by simp) (by decide) (by decide) mem85
  have saved86 := saved85.storeEvent entry (by simp) (by decide) (by decide) mem86
  refine ⟨s86, e86.reached, ?_, saved86, ⟨size86, kind86, word86⟩, ?_, ?_⟩
  · rw [e86.registers, e85.registers, e84.registers, e83.registers, e82.registers]
    exact args.stack
  · rw [e86.trace, e85.trace, e84.trace, e83.trace, e82.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    change s81.trace.length + 1 + 1 + 1 + 1 + 1 ≤ s81.trace.length + 40
    omega
  · rw [e86.effects, e85.effects, e84.effects, e83.effects, e82.effects]

theorem EventImage.sameMemory {place : Placement} {initial before after : Machine} {event : Event}
    (old : EventImage place initial before event) (memory : after.mem = before.mem) :
    EventImage place initial after event := by
  refine ⟨old.1.sameMemory memory, old.2.1.sameMemory memory, ?_⟩
  cases event with
  | idle errno => exact old.2.2.sameMemory memory
  | datagram sender bytes =>
    obtain ⟨senderImage, lengthImage, payloadImage, paddingImage⟩ := old.2.2
    refine ⟨?_, lengthImage.sameMemory memory, ?_, ?_⟩
    · unfold Discv5.ShellEndpoint.LinuxRISCV64.readEndpoint Discv5.ShellEndpoint.LinuxRISCV64.outputView
        endpointPlacement memoryView at *
      rw [memory]
      exact senderImage
    · intro i
      unfold ByteAt memoryView at *
      rw [memory]
      exact payloadImage i
    · intro i hi
      unfold ByteAt memoryView at *
      rw [memory]
      exact paddingImage i hi

end Discv5.ShellReceive.RISCV64.Linux
