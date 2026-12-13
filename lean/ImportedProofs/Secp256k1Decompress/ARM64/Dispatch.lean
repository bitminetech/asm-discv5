import ImportedProofs.Secp256k1Decompress.ARM64.Input

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Secp256k1LiftX (liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint)

def dispatched (s : State) : State := execute rejectGate s

structure Dispatch (initial afterLift : State) : Prop where
  pc : (dispatched afterLift).pc = initial.pc +
    if afterLift.readReg64 .x0 = 0#64 then 0x38#64 else 0x94#64
  status : (dispatched afterLift).readReg64 .x0 = afterLift.readReg64 .x0
  destination : (dispatched afterLift).readReg64 .x20 = afterLift.readReg64 .x20
  stack : (dispatched afterLift).sp = afterLift.sp
  memory : (dispatched afterLift).mem = afterLift.mem
  live : (dispatched afterLift).status = afterLift.status

theorem dispatch_effect {s t : State} (pc : t.pc = s.pc + 0x34#64) : Dispatch s t := by
  constructor <;> unfold dispatched <;> rw [reject_step] <;> split
  · change t.pc + 4#64 = s.pc + 0x38#64
    rw [pc, BitVec.add_assoc]
    rfl
  · change t.pc + 96#64 = s.pc + 0x94#64
    rw [pc, BitVec.add_assoc]
    rfl
  all_goals rfl

def hasDispatchTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ before frontTrace, hasLiftTrace s before frontTrace ∧ trace = frontTrace ++ [instructionObservation rejectGate before] ∧
    t = dispatched before ∧ before.pc = s.pc + 0x34#64 ∧ before.sp = s.sp - 256#64 ∧
    before.readReg64 .x0 = t.readReg64 .x0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem Entry.replay_dispatch {s : State} (h : Entry s) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧
      events.length ≤ 120014 ∧ t.sp = s.sp - 256#64 ∧ t.status = .Running ∧
      t.readReg64 .x20 = s.readReg64 .x1 ∧
      (∀ p, ¬ (Secp256k1LiftX.ARM64.wrapperScope (liftState s)).exclusive p →
        t.mem.cells p = (frameMem s 96#64).cells p) ∧
      hasDispatchTrace s t events ∧
      match liftX (inputTag s) (inputX s) with
      | none => t.pc = s.pc + 0x94#64 ∧ t.readReg64 .x0 = 5#64
      | some point => t.pc = s.pc + 0x38#64 ∧ t.readReg64 .x0 = 0#64 ∧
        returnedPoint (liftState s) t = montgomeryPoint point := by
  obtain ⟨events, before, run, bound, pc, stack, live, output, cells, traced, result⟩ := h.liftReturn
  have loaded := run.keeps_code (h.code .decompress)
  have step := rejectGate_replay pc loaded live
  let out := dispatched before
  have effect := dispatch_effect pc
  have cost : (events ++ [instructionObservation rejectGate before]).length ≤ 120014 := by
    rw [List.length_append]
    change events.length + 1 ≤ 120014
    omega
  refine ⟨_, out, run.append step, cost, effect.stack.trans stack, effect.live.trans live,
    effect.destination.trans output, fun p hp => by rw [effect.memory]; exact cells p hp,
    ⟨before, events, traced, rfl, rfl, pc, stack, effect.status.symm⟩, ?_⟩
  unfold workResult at result
  rw [h.liftTag, h.liftCoordinate] at result
  cases outcome : liftX (inputTag s) (inputX s) with
  | none =>
    simp only [outcome] at result

    have nonzero : before.readReg64 .x0 ≠ 0#64 := by rw [result.1]; decide
    exact ⟨effect.pc.trans (by rw [if_neg nonzero]), effect.status.trans result.1⟩
  | some point =>
    simp only [outcome] at result

    refine ⟨effect.pc.trans (by rw [if_pos result.1]), effect.status.trans result.1, ?_⟩
    unfold returnedPoint Secp256k1LiftX.ARM64.LimbSlot.contents
    rw [effect.memory]
    exact result.2

end Discv5.Imported.Secp256k1Decompress.ARM64
