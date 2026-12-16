import ImportedProofs.Discv5SendMessage.X86_64Whole
import ImportedProofs.Discv5SendMessage.X86_64DrawBudget

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


noncomputable def charge (_c : Context l i code) : Label → Nat
  | .body xs => xs.length
  | .draw d _ => drawBound d
  | .copy => 36
  | .find => 155414
  | .storeBE => 68
  | .encode => PacketEncode.X86_64.instructionBound (packet i (material i))
  | .send => 2740

variable {c : Context l i code} {initial t : Cpu}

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
      have len := (X86_64.discv5_copy.equal.termination _ _ entry).2.1 _ _ run
      rw [Event.steps,len.2,args.2.2,charge]
      decide
  | find _ _ _ step =>
    cases step with
    | find entry run =>
      obtain ⟨_,_,_,bound,unique,_⟩ := X86_64.discv5_session_find.equal.termination _ _ entry
      rw [Event.steps,(unique _ _ run).2]
      exact bound
  | storeBE _ _ step =>
    cases step with
    | storeBE entry run =>
      exact ((X86_64.discv5_store_be.equal.termination _ _ entry).2 _ _ run).2.1
  | encode _ step =>
    cases step with
    | encode entry run =>
      exact (X86_64.discv5_packet_encode.equal.termination _ _ _ _ _ _ _ _ _ _ _ entry).2.2 _ _ run
  | @send s child _ _ _ _ _ _ step =>
    cases step with
    | send entry run =>
      obtain ⟨_,_,_,bound,unique⟩ := X86_64.discv5_send_packet.equal.termination _ _ _ entry
      rw [Event.steps,(unique _ _ run).2]
      exact bound

theorem Recorded.budget {ls es} (h : Recorded c initial ls es) :
    (es.map Event.steps).sum ≤ (ls.map (charge c)).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (event_budget head) ih

noncomputable def instructionBound (c : Context l i code) (initial : Cpu) :=
  ((labels initial.rip l initial i).map (charge c)).sum

theorem execution_budget {es} (h : Invocation c initial) (run : Execution c initial es t) :
    (es.map Event.steps).sum ≤ instructionBound c initial :=
  (correct h run).1.budget

end Discv5.SendMessage.X86_64
