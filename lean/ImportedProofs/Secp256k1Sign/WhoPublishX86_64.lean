import ImportedProofs.Secp256k1Sign.WhoSendX86_64
import ImportedProofs.Secp256k1Sign.WhoQueue

namespace Discv5.OnWhoareyou.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open SendMessage (Layout queueRecord queueUsed queue_used_region reservation)
open Discv5.SendPacket.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {wire : ByteArray} {l : Layout} {i : SendMessage.Input} {s : Cpu}

variable {t : Cpu}

theorem queue_regions (q : QueueArgs s l i wire) :
    actionBytes s = ⟨(queueRecord l i (sendLength wire)).base,sendLength wire⟩ ∧
    usedWord s = ⟨(queueUsed l).base,8⟩ := by
  unfold actionBytes usedWord Action.X86_64.output Action.X86_64.countField
  rw [q.buffer,q.used,q.packet]
  exact ⟨rfl,rfl⟩

theorem publish (q : QueueArgs s l i wire)
    (h : SendPacket.X86_64.Published s
      ⟨reservation i (sendLength wire),i.destination,i.padding,wire⟩ t) :
    SendMessage.Published (byteView t.mem) l i
      ⟨reservation i (sendLength wire),i.destination,i.padding,wire⟩ := by
  obtain ⟨record,used⟩ := queue_regions q
  unfold SendPacket.X86_64.Published at h
  rw [record,used,byteView_read64,byteView_read64] at h
  exact h

theorem queue_result (v : l.Valid i) (q : QueueArgs s l i wire)
    (apart : ∀ q, l.actions.Contains q → ¬ LocalWrite s q)
    (run : SendPacket.X86_64.Result s t i.destination i.padding wire) :
    QueueResult (byteView s.mem) (byteView t.mem) l i wire := by
  unfold SendPacket.X86_64.Result at run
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
    exact run.2 a (apart a inside) out word
  · have short := queue_short (wire := wire) (i := i) (Nat.lt_of_not_le room)
    rw [short] at run ⊢
    refine ⟨v.actions.1,?_⟩
    intro a inside
    exact run a (apart a inside)

end Discv5.OnWhoareyou.X86_64
