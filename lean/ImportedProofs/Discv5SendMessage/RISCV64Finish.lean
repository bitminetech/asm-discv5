import ImportedProofs.Discv5SendMessage.RISCV64Draw
import ImportedProofs.Discv5SendMessage.Finish

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.SendPacket.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine}

variable {t : Machine}

theorem queue_keeps (v : l.Valid i) (q : QueueArgs s p l i) (ok : PacketReady (ramView p s) l i)
    {r : Crypto.Baseline.Region} (valid : r.Valid)
    (stack : ∀ a, r.Contains a → ¬ privatePhysical p s (p.physical a))
    (separate : ∀ a b, r.Contains a → l.actions.Contains b → p.physical a ≠ p.physical b)
    (run : SendPacket.RISCV64.Result p s t i.destination i.padding (wire i (material i))) :
    PacketEncode.SameBytes (ramView p s) (ramView p t) r := by
  unfold SendPacket.RISCV64.Result expected at run
  rw [q.capacity,q.used,← ok.send] at run
  refine ⟨valid,?_⟩
  intro a h
  by_cases room : sendLength i ≤ i.capacity - 24 - i.used
  · rw [queue_fits ok room] at run
    obtain ⟨record,used⟩ := queue_regions q
    have area := (queue_record_region v ok room).2.1
    have count := (queue_used_region v).2
    have sep : ¬ outputPhysical p s (p.physical a) := by
      rintro ⟨b,touched,equal⟩
      rw [record,used] at touched
      rcases touched with first|second
      · exact separate a b h (area.2 b first) equal.symm
      · exact separate a b h (count.2 b second) equal.symm
    exact congrArg (fun b => Option.getD b 0) (run.2 _ (stack a h) sep)
  · rw [queue_short ok (Nat.lt_of_not_le room)] at run
    exact congrArg (fun b => Option.getD b 0) (run _ (stack a h))

theorem send_result {r m : Arm64.Memory} (v : l.Valid i) (input : AtEncoder l i r m)
    (after : Dispatch l i m (ramView p s) 0)
    (q : QueueArgs s p l i)
    (stack : ∀ a, l.stateArea.Contains a ∨ l.scratch.Contains a ∨ l.actions.Contains a →
      ¬ privatePhysical p s (p.physical a))
    (distinct : ∀ a b, l.stateArea.Contains a ∨ l.scratch.Contains a ∨ l.actions.Contains a →
      l.actions.Contains b → p.physical a = p.physical b → a = b)
    (run : SendPacket.RISCV64.Result p s t i.destination i.padding (wire i (material i))) :
    Functional l i r (ramView p t) := by
  have ok := after.ready rfl
  have actions := queue_result v q ok (fun a h => stack a (.inr (.inr h)))
    (fun a b h => distinct a b (.inr (.inr h))) run
  refine encode_sent v input after actions
    (queue_keeps v q ok v.state.1 (fun a h => stack a (.inl h)) ?_ run)
    (queue_keeps v q ok v.scratch.1 (fun a h => stack a (.inr (.inl h))) ?_ run)
  · intro a b h w eq
    have equal := distinct a b (.inl h) w eq
    exact v.stateActions b ⟨equal ▸ h,w⟩
  · intro a b h w eq
    have equal := distinct a b (.inr (.inl h)) w eq
    exact v.scratchActions b ⟨equal ▸ h,w⟩

end Discv5.SendMessage.RISCV64
