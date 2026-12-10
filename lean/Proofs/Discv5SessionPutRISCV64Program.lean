import Proofs.Discv5SessionPutRISCV64Return
import Proofs.Discv5SessionPutRISCV64Deterministic

namespace Discv5.SessionPut.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

structure Result (p : Placement) (s : Machine) (base : Address) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some (link s)
  pointer : t.regs.get? .x10 = some (SelectedAddress p s)
  payload : ∀ i < 112, (view p t).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) =
    payloadByte (resultPayload p s) i
  unchanged : ∀ addr, (tableLoan p s).Contains addr → ¬ (outputSlot p s).Contains addr →
    (view p t).byteAt addr = (view p s).byteAt addr
  stack : t.regs.get? .x2 = s.regs.get? .x2
  saved : ∀ i < 13, savedGpr t i = savedGpr s i
  frame : ObserveFrame p s t

def fullTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  prepareTrace s base ++ lookupTrace p s base ++ selectTrace p s base ++ copiesTrace p s base ++
    payloadTrace p s base ++ returnTrace s base

theorem execution_segment {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace, PatchSegment p s base s trace t ∧ trace.length ≤ 155945 ∧ GrantedTrace p s base trace ∧ trace = fullTrace p s base ∧ Result p s base t := by
  obtain ⟨first, setupLength, setupGrants, ready⟩ := prepare entry
  obtain ⟨foundState, lookup, second, lookupLength, lookupGranted, lookupEq, found⟩ := invoke_find entry ready
  obtain ⟨selectedState, choice, third, choiceLength, choiceGrant, choiceEq, chosen⟩ := select_slot entry found
  have context := context_from_selection found chosen
  obtain ⟨copiedState, copies, fourth, copiesLength, copyGrant, copyEq, copied⟩ := copy_inputs entry chosen.state.cursor context
  obtain ⟨written, stores, fifth, storesLength, payloadGrant, payloadEq, payload⟩ := write_payload entry copied
  obtain ⟨t, restore, sixth, returnLength, returnGrant, returnEq, result⟩ := return_with_selection entry payload
  refine ⟨t, _, first.append (second.append (third.append (fourth.append (fifth.append sixth)))), ?_,
    setupGrants.append (lookupGranted.append (choiceGrant.append (copyGrant.append (payloadGrant.append returnGrant)))), ?_,
    result.pc, result.result, ?_, ?_, result.stack, result.saved, result.frame⟩
  · simp only [List.length_append]
    omega
  · simp only [fullTrace, lookupEq, choiceEq, copyEq, payloadEq, returnEq, List.append_assoc]
  · intro i within
    change (t.mem[(p.physical (SelectedAddress p s + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [result.memory]
    exact payload.bytes i within
  · intro addr inTable outside
    exact frame_byte entry result.frame (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨inTable, outside⟩)))))))

theorem execution {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace, Replay base (link s) s trace t ∧ trace.length ≤ 155945 ∧ GrantedTrace p s base trace ∧ trace = fullTrace p s base ∧ Result p s base t := by
  obtain ⟨t, trace, segment, bound, granted, exactTrace, result⟩ := execution_segment entry
  exact ⟨t, trace, segment.raw, bound, granted, exactTrace, result⟩

theorem total_replay {p : Placement} {s u : Machine} {base : Address} {head : List Access}
    (entry : Entry p s base) (partialRun : Replay base (link s) s head u) :
    ∃ t suffix, Replay base (link s) u suffix t ∧ head.length + suffix.length ≤ 155945 ∧ Result p s base t := by
  obtain ⟨t, events, complete, count, _, _, result⟩ := execution entry
  obtain ⟨suffix, eq, tail⟩ := complete.prefix result.pc partialRun
  exact ⟨t, suffix, tail, by simpa [eq] using count, result⟩

theorem prefix_observations {p : Placement} {s u : Machine} {base : Address} {head : List Access}
    (entry : Entry p s base) (run : Replay base (link s) s head u) :
    head = (fullTrace p s base).take head.length ∧ GrantedTrace p s base head := by
  obtain ⟨t, events, complete, _, grants, traceEq, result⟩ := execution entry
  obtain ⟨suffix, split, _⟩ := complete.prefix result.pc run
  refine ⟨?_, ?_⟩
  · rw [← traceEq, split]
    exact List.take_left.symm
  · intro e listed
    exact grants e (split.symm ▸ List.mem_append_left _ listed)

theorem completed_trace {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (completed : Completed base s t trace) :
    trace = fullTrace p s base := by
  obtain ⟨u, events, run, _, _, traceEq, result⟩ := execution entry
  obtain ⟨eventsEq, _⟩ := completed.1.unique run completed.2 result.pc
  exact eventsEq.trans traceEq

theorem functional {p : Placement} {s t : Machine} {base : Address} {events : List Access}
    (entry : Entry p s base) (complete : Replay base (link s) s events t)
    (returned : t.regs.get? .PC = some (link s)) : Result p s base t := by
  obtain ⟨u, _, run, _, _, _, result⟩ := execution entry
  obtain ⟨_, rfl⟩ := complete.unique run returned result.pc
  exact result

end Discv5.SessionPut.RISCV64
