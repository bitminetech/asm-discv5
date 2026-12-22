import ImportedProofs.Secp256k1Sign.WhoSendARM64
import ImportedProofs.Secp256k1Sign.WhoQueue

namespace Discv5.OnWhoareyou.ARM64
open Arm64
open Discv5.Baseline
open SendMessage (Layout queueRecord queueUsed queue_used_region reservation)
open Discv5.SendPacket.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {wire : ByteArray} {l : Layout} {i : SendMessage.Input} {s : State}

variable {t : State}

theorem queue_regions (q : QueueArgs s l i wire) :
    actionBytes s = ⟨(queueRecord l i (sendLength wire)).base,sendLength wire⟩ ∧
    usedWord s = ⟨(queueUsed l).base,8⟩ := by
  unfold actionBytes usedWord Action.ARM64.output Action.ARM64.countField
  rw [q.buffer,q.used,q.packet]
  exact ⟨rfl,rfl⟩

theorem publish (q : QueueArgs s l i wire)
    (h : SendPacket.ARM64.Published s
      ⟨reservation i (sendLength wire),i.destination,i.padding,wire⟩ t) :
    SendMessage.Published t.mem l i
      ⟨reservation i (sendLength wire),i.destination,i.padding,wire⟩ := by
  obtain ⟨record,used⟩ := queue_regions q
  unfold SendPacket.ARM64.Published at h
  rw [record,used] at h
  exact h

theorem queue_result (v : l.Valid i) (q : QueueArgs s l i wire)
    (apart : ∀ q, l.actions.Contains q → ¬ LocalWrite s q)
    (run : SendPacket.ARM64.Result s t i.destination i.padding wire) :
    QueueResult s.mem t.mem l i wire := by
  unfold SendPacket.ARM64.Result at run
  rw [q.capacity,q.used,← enqueue] at run
  unfold QueueResult
  by_cases room : sendLength wire ≤ i.capacity - 24 - i.used
  · have success := queue_fits room
    rw [success] at run ⊢
    refine ⟨publish q run.1,?_⟩
    intro a inside unused outside
    obtain ⟨record,used⟩ := queue_regions q
    have out : ¬(actionBytes s).Contains a := by rw [record]; exact outside
    have word : ¬(usedWord s).Contains a := by rw [used]; exact unused
    unfold Memory.read8
    rw [run.2 a (apart a inside) out word]
  · have short := queue_short (wire := wire) (i := i) (Nat.lt_of_not_le room)
    rw [short] at run ⊢
    refine ⟨v.actions.1,?_⟩
    intro a inside
    unfold Memory.read8
    rw [run a (apart a inside)]

end Discv5.OnWhoareyou.ARM64
