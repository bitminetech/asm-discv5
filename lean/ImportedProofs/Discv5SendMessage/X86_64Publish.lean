import ImportedProofs.Discv5SendMessage.X86_64Queue

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.SendPacket.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : Cpu}

variable {t : Cpu}

theorem queue_regions (q : QueueArgs s l i) :
    actionBytes s = ⟨(queueRecord l i (sendLength i)).base,sendLength i⟩ ∧
    usedWord s = ⟨(queueUsed l).base,8⟩ := by
  unfold actionBytes usedWord Action.X86_64.output Action.X86_64.countField
  rw [q.buffer,q.used,q.packet]
  exact ⟨rfl,rfl⟩

theorem publish (q : QueueArgs s l i)
    (h : SendPacket.X86_64.Published s
      ⟨reservation i (sendLength i),i.destination,i.padding,wire i (material i)⟩ t) :
    SendMessage.Published (byteView t.mem) l i
      ⟨reservation i (sendLength i),i.destination,i.padding,wire i (material i)⟩ := by
  obtain ⟨record,used⟩ := queue_regions q
  unfold SendPacket.X86_64.Published at h
  rw [record,used,byteView_read64,byteView_read64] at h
  exact h

theorem queue_result (v : l.Valid i) (q : QueueArgs s l i) (ok : PacketReady (byteView s.mem) l i)
    (apart : ∀ q, l.actions.Contains q → ¬ LocalWrite s q)
    (run : SendPacket.X86_64.Result s t i.destination i.padding (wire i (material i))) :
    QueueResult (byteView s.mem) (byteView t.mem) l i := by
  unfold SendPacket.X86_64.Result at run
  rw [q.capacity,q.used,← ok.send] at run
  unfold QueueResult
  by_cases room : sendLength i ≤ i.capacity - 24 - i.used
  · have success := queue_fits ok room
    rw [success] at run ⊢
    refine ⟨publish q run.1,?_⟩
    intro a inside unused outside
    obtain ⟨record,used⟩ := queue_regions q
    have out : ¬(actionBytes s).Contains a := by rw [record]; exact outside
    have word : ¬(usedWord s).Contains a := by rw [used]; exact unused
    exact run.2 a (apart a inside) out word
  · have short := queue_short ok (Nat.lt_of_not_le room)
    rw [short] at run ⊢
    refine ⟨v.actions.1,?_⟩
    intro a inside
    exact run a (apart a inside)

end Discv5.SendMessage.X86_64
