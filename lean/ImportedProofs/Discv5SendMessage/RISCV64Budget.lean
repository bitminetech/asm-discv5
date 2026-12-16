import ImportedProofs.Discv5SendMessage.RISCV64Whole
import ImportedProofs.Discv5SendMessage.RISCV64DrawBudget

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


noncomputable def charge (c : Context p l i code) : Label → Nat
  | .body xs => xs.length
  | .draw d _ => drawBound c d
  | .copy => 226
  | .find => 153382
  | .storeBE => 51
  | .encode => PacketEncode.RISCV64.instructionBound (packet i (material i))
  | .send => 18000

variable {c : Context p l i code} {initial t : Machine}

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
      have len := (RISCV64.discv5_copy.equal.termination _ _ _ entry).2.1 _ _ run
      have count := Option.some.inj (entry.lengthRegister.symm.trans args.2.2)
      rw [Event.steps,len,Copy.RISCV64.output,count,charge]
      exact Nat.le_refl _
  | find _ _ _ step =>
    cases step with
    | find entry run =>
      obtain ⟨_,_,_,bound,unique,_⟩ := RISCV64.discv5_session_find.equal.termination _ _ _ entry
      rw [Event.steps,(unique _ _ run).2]
      exact bound
  | storeBE _ _ step =>
    cases step with
    | storeBE entry run =>
      exact ((RISCV64.discv5_store_be.equal.termination _ _ _ entry).2 _ _ run).2
  | encode _ step =>
    cases step with
    | encode entry run =>
      exact (RISCV64.discv5_packet_encode.equal.termination _ _ _ _ _ _ _ _ _ _ entry).2.2 _ _ run
  | @send s child _ _ _ _ _ _ step =>
    cases step with
    | send entry run =>
      obtain ⟨_,_,_,bound,_,_,_,_,unique⟩ := RISCV64.discv5_send_packet.equal.termination _ _ _ _ entry
      rw [Event.steps,(unique _ _ run).2]
      exact bound

theorem Recorded.budget {ls es} (h : Recorded c initial ls es) :
    (es.map Event.steps).sum ≤ (ls.map (charge c)).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (event_budget head) ih

noncomputable def instructionBound (c : Context p l i code) (initial : Machine) :=
  ((labels c.base l initial i).map (charge c)).sum

theorem execution_budget {es} (h : Invocation c initial) (run : Execution c initial es t) :
    (es.map Event.steps).sum ≤ instructionBound c initial :=
  (correct h run).1.budget

end Discv5.SendMessage.RISCV64
