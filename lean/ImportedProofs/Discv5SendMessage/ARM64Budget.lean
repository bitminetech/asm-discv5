import ImportedProofs.Discv5SendMessage.ARM64Whole
import ImportedProofs.Discv5SendMessage.ARM64DrawBudget

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


noncomputable def charge (_c : Context l i code) : Label → Nat
  | .body xs => xs.length
  | .draw d _ => drawBound d
  | .copy => 28
  | .find => 121113
  | .storeBE => 23
  | .encode => PacketEncode.ARM64.instructionBound (packet i (material i))
  | .send => 12000

variable {c : Context l i code} {initial t : State}

theorem event_budget {label e} (h : Observed c initial label e) :
    e.steps ≤ charge c label := by
  cases h with
  | body eq =>
    cases eq
    exact Nat.le_refl _
  | draw call loan step => exact draw_budget (initial := initial) (.draw call loan step)
  | @copy s child t e call args step =>
    cases step with
    | copy entry run =>
      obtain ⟨_,_,_,_,len,_,unique,_⟩ := ARM64.discv5_copy.equal.termination _ entry
      rw [Event.steps,(unique _ _ run).2,len]
      have size : Copy.ARM64.size child = 32 := congrArg BitVec.toNat args.2.2
      rw [size,charge]
  | find _ _ _ step =>
    cases step with
    | find entry run =>
      obtain ⟨_,_,_,_,_,_,bound⟩ := ARM64.discv5_session_find.equal.termination _ entry
      exact bound _ _ run.1
  | storeBE _ _ step =>
    cases step with
    | storeBE entry run =>
      exact Nat.le_refl _
  | encode _ step =>
    cases step with
    | encode entry run =>
      exact (ARM64.discv5_packet_encode.equal.termination _ _ _ _ _ _ _ _ _ entry).2.2 _ _ run
  | @send s child _ _ _ _ _ _ step =>
    cases step with
    | send entry run =>
      obtain ⟨_,_,_,bound,unique⟩ := ARM64.discv5_send_packet.equal.termination _ _ entry
      rw [Event.steps,(unique _ _ run).2]
      apply Nat.le_trans bound
      have limit := entry.lengthLimit
      rw [charge,SendPacket.ARM64.executionBound,SendPacket.length,SendPacket.dataOffset]
      omega

theorem Recorded.budget {ls es} (h : Recorded c initial ls es) :
    (es.map Event.steps).sum ≤ (ls.map (charge c)).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (event_budget head) ih

noncomputable def instructionBound (c : Context l i code) (initial : State) :=
  ((labels initial.pc l initial i).map (charge c)).sum

theorem execution_budget {es} (h : Invocation c initial) (run : Execution c initial es t) :
    (es.map Event.steps).sum ≤ instructionBound c initial :=
  (correct h run).1.budget

end Discv5.SendMessage.ARM64
