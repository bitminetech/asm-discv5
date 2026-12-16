import ImportedProofs.Discv5SendMessage.X86_64Draw
import ImportedProofs.Discv5SendMessage.Finish

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.SendPacket.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : Cpu}

variable {t : Cpu}

theorem queue_keeps (v : l.Valid i) (q : QueueArgs s l i) (ok : PacketReady (byteView s.mem) l i)
    {r : Crypto.Baseline.Region} (valid : r.Valid)
    (stack : ∀ a, r.Contains a → ¬ LocalWrite s a)
    (separate : ∀ a b, r.Contains a → l.actions.Contains b → a ≠ b)
    (run : SendPacket.X86_64.Result s t i.destination i.padding (wire i (material i))) :
    PacketEncode.SameBytes (byteView s.mem) (byteView t.mem) r := by
  unfold SendPacket.X86_64.Result at run
  rw [q.capacity,q.used,← ok.send] at run
  refine ⟨valid,?_⟩
  intro a h
  by_cases room : sendLength i ≤ i.capacity - 24 - i.used
  · rw [queue_fits ok room] at run
    obtain ⟨record,used⟩ := queue_regions q
    have area := (queue_record_region v ok room).2.1
    have count := (queue_used_region v).2
    have recordFree : ¬ (actionBytes s).Contains a := by
      rw [record]
      exact fun hit => separate a a h (area.2 a hit) rfl
    have countFree : ¬ (usedWord s).Contains a := by
      rw [used]
      exact fun hit => separate a a h (count.2 a hit) rfl
    exact run.2 a (stack a h) recordFree countFree
  · rw [queue_short ok (Nat.lt_of_not_le room)] at run
    exact run a (stack a h)

theorem send_result {r m : Arm64.Memory} (v : l.Valid i) (input : AtEncoder l i r m)
    (after : Dispatch l i m (byteView s.mem) 0)
    (q : QueueArgs s l i)
    (stack : ∀ a, l.stateArea.Contains a ∨ l.scratch.Contains a ∨ l.actions.Contains a →
      ¬ LocalWrite s a)
    (run : SendPacket.X86_64.Result s t i.destination i.padding (wire i (material i))) :
    Functional l i r (byteView t.mem) := by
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

end Discv5.SendMessage.X86_64
