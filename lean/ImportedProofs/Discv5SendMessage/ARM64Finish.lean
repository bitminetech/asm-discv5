import ImportedProofs.Discv5SendMessage.ARM64Draw
import ImportedProofs.Discv5SendMessage.Finish

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.SendPacket.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : State}

variable {t : State}

theorem queue_cell (v : l.Valid i) (q : QueueArgs s l i) (ok : PacketReady s.mem l i)
    (run : SendPacket.ARM64.Result s t i.destination i.padding (wire i (material i)))
    (a : Address) (stack : ¬LocalWrite s a) (outside : ¬l.actions.Contains a) :
    t.mem.cells a = s.mem.cells a := by
  unfold SendPacket.ARM64.Result at run
  rw [q.capacity,q.used,← ok.send] at run
  by_cases room : sendLength i ≤ i.capacity - 24 - i.used
  · rw [queue_fits ok room] at run
    obtain ⟨record,used⟩ := queue_regions q
    have area := (queue_record_region v ok room).2.1
    have count := (queue_used_region v).2
    have recordFree : ¬ (actionBytes s).Contains a := by
      rw [record]
      exact fun hit => outside (area.2 a hit)
    have countFree : ¬ (usedWord s).Contains a := by
      rw [used]
      exact fun hit => outside (count.2 a hit)
    exact run.2 a stack recordFree countFree
  · rw [queue_short ok (Nat.lt_of_not_le room)] at run
    exact run a stack

theorem queue_keeps (v : l.Valid i) (q : QueueArgs s l i) (ok : PacketReady s.mem l i)
    {r : Crypto.Baseline.Region} (valid : r.Valid)
    (stack : ∀ a, r.Contains a → ¬ LocalWrite s a)
    (separate : ∀ a b, r.Contains a → l.actions.Contains b → a ≠ b)
    (run : SendPacket.ARM64.Result s t i.destination i.padding (wire i (material i))) :
    PacketEncode.SameBytes s.mem t.mem r := by
  refine ⟨valid,?_⟩
  intro a h
  exact Crypto.ARM64.Imported.read8_of_cell a
    (queue_cell v q ok run a (stack a h) (fun hit => separate a a h hit rfl))

theorem send_result {r m : Arm64.Memory} (v : l.Valid i) (input : AtEncoder l i r m)
    (after : Dispatch l i m s.mem 0)
    (q : QueueArgs s l i)
    (stack : ∀ a, l.stateArea.Contains a ∨ l.scratch.Contains a ∨ l.actions.Contains a →
      ¬ LocalWrite s a)
    (run : SendPacket.ARM64.Result s t i.destination i.padding (wire i (material i))) :
    Functional l i r t.mem := by
  have ok := after.ready rfl
  have actions := queue_result v q ok (fun a h => stack a (.inr (.inr h)))
    run
  refine encode_sent v input after actions
    (queue_keeps v q ok v.state.1 (fun a h => stack a (.inl h)) ?_ run)
    (queue_keeps v q ok v.scratch.1 (fun a h => stack a (.inr (.inl h))) ?_ run)
  · intro a b h w eq
    have equal := eq
    exact v.stateActions b ⟨equal ▸ h,w⟩
  · intro a b h w eq
    have equal := eq
    exact v.scratchActions b ⟨equal ▸ h,w⟩

end Discv5.SendMessage.ARM64
