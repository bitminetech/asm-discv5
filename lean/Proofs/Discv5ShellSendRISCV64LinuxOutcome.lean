import Proofs.Discv5ShellSendRISCV64LinuxReturn
import Proofs.Discv5ShellSendRISCV64LinuxStatus

namespace Discv5.ShellSend.RISCV64.Linux

set_option linter.unusedSimpArgs false

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

structure EventReady (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (rf : Registers) (state : RunState) (error : Address) : Prop where
  reached : Reached place completion initial action state (sitePC (pc initial) 40)
  stack : state.registers .stack = (frame initial).base
  frame : SavedFrame place initial state.machine rf
  size : WordAt place state.machine (eventAddress initial) 24#64
  kind : WordAt place state.machine (eventAddress initial + 8#64) 7#64
  result : WordAt place state.machine (eventAddress initial + 16#64) error

theorem writeEventError {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion}
    {before : RunState} {rf : Registers} {error : Address}
    (entry : Entry place table socket action initial)
    (reach : Reached place completion initial action before (sitePC (pc initial) 39))
    (stack : before.registers .stack = (frame initial).base)
    (event : before.registers .s3 = eventAddress initial)
    (value : before.registers .s4 = error)
    (saved : SavedFrame place initial before.machine rf)
    (size : WordAt place before.machine (eventAddress initial) 24#64)
    (kind : WordAt place before.machine (eventAddress initial + 8#64) 7#64) :
    ∃ after, EventReady place completion initial action rf after error ∧
      after.trace.length = before.trace.length + 1 ∧ after.effects = before.effects ∧
      after.trace = before.trace ++ nativePlan initial [39] := by
  let base := pc initial
  have grant := eventStoreGrant entry (offset := 16) (by decide) (by decide)
  have store : StoreGranted initial ((operation 39).writeAddress before.registers) := by
    change StoreGranted initial (some (before.registers .s3 + 16#64))
    rw [event]
    exact grant
  have edge : nextPC base 39 before.registers = sitePC base 40 := by
    change base + 106#64 + 4#64 = base + 110#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨after, written⟩ := continueAt entry 39 reach (by decide) rfl (fun _ h => by cases h)
    store (fun h => (by decide : (39 : Slot) ≠ 49) h |>.elim) edge
  have memory : after.machine.mem =
      (writeRAM before.machine (place.backing (eventAddress initial + 16#64)) 8 error).mem := by
    have effect := written.memory
    change after.machine.mem =
      (writeRAM before.machine (place.backing (before.registers .s3 + 16#64)) 8 (before.registers .s4)).mem at effect
    rw [event, value] at effect
    exact effect
  refine ⟨after, ⟨written.reached, ?_, ?_, ?_, ?_, writeWord entry grant memory⟩, ?_, written.effects, ?_⟩
  · rw [written.registers]
    exact stack
  · intro i
    have fits : 8 * i.val + 8 ≤ 192 := by have := i.isLt; omega
    have aligned : (8 * i.val) % 8 = 0 := by omega
    exact WordAt.otherWrite entry grant (saved i) ((frameStoreGrant entry aligned fits) _ rfl).2
      (frameEventApart entry fits (by decide)) memory
  · have atZero : WordAt place before.machine (eventAddress initial + 0#64) 24#64 := by
      rw [BitVec.add_zero]
      exact size
    have writtenSize := WordAt.otherWrite entry grant atZero
      ((eventStoreGrant entry (offset := 0) (by decide) (by decide)) _ rfl).2
      (wordOffsetApart (eventAddress initial) (left := 0) (right := 16) (by decide) (by decide) (by decide))
      memory
    simpa only [BitVec.add_zero] using writtenSize
  · exact WordAt.otherWrite entry grant kind
      ((eventStoreGrant entry (offset := 8) (by decide) (by decide)) _ rfl).2
      (wordOffsetApart (eventAddress initial) (left := 8) (right := 16) (by decide) (by decide) (by decide))
      memory
  · rw [written.trace, List.length_append]
    rfl
  · exact written.plannedTrace reach (by decide) rfl (by
      change some (before.registers .s3 + 16#64) = some (eventAddress initial + 16#64)
      rw [event])

theorem invalidKindEvent {place : Placement} {table : DescriptorTable} {socket : Socket}
    {kind : UInt64} {initial : Machine} {completion : Completion} {state : RunState}
    {rf : Registers} (entry : Entry place table socket (.other kind) initial)
    (ready : Preamble place completion initial (.other kind) rf state) :
    ∃ after, EventReady place completion initial (.other kind) rf after 22#64 ∧
      after.trace.length = 21 ∧ after.effects = [] ∧
      after.trace = nativePlan initial [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,39] := by
  obtain ⟨branch, taken⟩ := branchKindOther entry ready
  have stack : branch.registers .stack = (frame initial).base := by
    rw [taken.registers]
    exact ready.stack
  have event : branch.registers .s3 = eventAddress initial := by
    rw [taken.registers]
    exact ready.event
  have result : branch.registers .s4 = 22#64 := by
    rw [taken.registers]
    exact ready.error
  obtain ⟨after, verified, count, effects, seen⟩ := writeEventError entry taken.reached stack event result
    (fun i => (ready.frame i).sameMemory taken.memory)
    (ready.eventSize.sameMemory taken.memory) (ready.eventKind.sameMemory taken.memory)
  refine ⟨after, verified, ?_, effects.trans (taken.effects.trans ready.effects), ?_⟩
  · rw [count, taken.trace, List.length_append, ready.count]
    rfl
  · rw [seen, taken.plannedTrace ready.reached (by decide) rfl rfl, ready.trace]
    simp only [nativePlan, List.map_cons, List.map_nil, List.append_assoc, List.nil_append, List.cons_append, List.append_nil]

end Discv5.ShellSend.RISCV64.Linux
