import ImportedProofs.Discv5ENRDecode.ARM64PointAddRun
import ImportedProofs.Discv5ENRDecode.ARM64PointDoubleRun

namespace Discv5.ENRDecode.ARM64.PointMul

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointMul Crypto.Secp256k1.PointMul.ARM64
open Curve (after take_span)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

variable {b : BitVec 64} {s t u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

theorem args_ready (s : State) (c : Child) :
    ReplayReady mark known ((c.events s).map observationAccesses) := by
  apply keccakReadyNoReads
  intro e h
  rcases List.mem_append.mp h with args | call
  · exact wrapperNoRead_events (ops := c.arguments) (by cases c <;> decide +kernel) s e args
  · rw [List.mem_singleton.mp call]
    cases c <;> rfl

structure Data (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64) (s : State) : Prop where
  base : availableSpan mark known (s.sp + 192#64) 96
  acc : availableSpan mark known s.sp 96
  scalar : availableSpan mark known (s.readReg64 .x20) 32
  table : availableSpan mark known (b + 0xd50#64) 72
  coef : availableSpan mark known (b + 0xe60#64) 32

theorem Data.later (d : Data mark known b s) (ev : List InstructionObservation)
    (sp : t.sp = s.sp) (scalar : t.readReg64 .x20 = s.readReg64 .x20) :
    Data mark (after known ev) b t := by
  constructor
  · rw [sp]; exact availableSpan_after d.base _
  · rw [sp]; exact availableSpan_after d.acc _
  · rw [scalar]; exact availableSpan_after d.scalar _
  · exact availableSpan_after d.table _
  · exact availableSpan_after d.coef _

theorem twice (w : Work b s) (pc : s.pc = b + 160#64) (d : Data mark known b s)
    (trace : Crypto.Secp256k1.PointDouble.ARM64.Transcript (doubleBase b) (Child.double.entered s) es) :
    let events := Child.double.events s ++ es
    ReplayReady mark known (events.map observationAccesses) ∧
    availableSpan mark (after known events) (s.sp + 96#64) 96 := by
  have regs := Child.double.prepared (base := b) (s := s) pc
  have h := d.later (Child.double.events s) (t := s) rfl rfl
  obtain ⟨ok,point⟩ := PointDouble.run (w.enter_double pc) trace (mark := mark)
    (known := after known (Child.double.events s))
    (by rw [regs.first]; simpa using h.acc)
    (by unfold doubleBase; rw [BitVec.add_assoc]; exact h.coef)
    (by unfold doubleBase; rw [BitVec.add_assoc]; exact fun i fit => h.table i (by omega))
  have dst : (Child.double.entered s).readReg64 .x1 = s.sp + 96#64 := regs.output
  rw [dst] at point
  dsimp only
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨args_ready _ _,ok⟩,point⟩

theorem plus (w : Work b s) (pc : s.pc = b + 172#64) (d : Data mark known b s)
    (second : availableSpan mark known (s.sp + 96#64) 96)
    (trace : Crypto.Secp256k1.PointAdd.ARM64.Transcript (addBase b) (Child.add.entered s) es) :
    ReplayReady mark known ((Child.add.events s ++ es).map observationAccesses) := by
  have regs := Child.add.prepared (base := b) (s := s) pc
  have h := d.later (Child.add.events s) (t := s) rfl rfl
  obtain ⟨ok,_⟩ := PointAdd.run (w.enter_add pc) trace (mark := mark)
    (known := after known (Child.add.events s))
    (by rw [regs.first]; exact availableSpan_after second _)
    (by rw [regs.second rfl]; exact h.base)
    (by unfold addBase; rw [BitVec.add_assoc]; exact h.coef)
    (by unfold addBase; rw [BitVec.add_assoc]; exact fun i fit => h.table i (by omega))
  rw [List.map_append,replayReady_append]
  exact ⟨args_ready _ _,ok⟩

end Discv5.ENRDecode.ARM64.PointMul
