import ImportedProofs.Discv5SendMessage.RISCV64Queue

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

theorem queue_regions (q : QueueArgs s p l i) :
    outputRegion p s = ⟨(queueRecord l i (sendLength i)).base,sendLength i⟩ ∧
    countRegion p s = ⟨(queueUsed l).base,8⟩ := by
  unfold outputRegion countRegion Action.RISCV64.output Action.RISCV64.countField
  rw [q.buffer,q.used,q.packet]
  exact ⟨rfl,rfl⟩

theorem publish (q : QueueArgs s p l i)
    (h : SendPacket.RISCV64.Published p s
      ⟨reservation i (sendLength i),i.destination,i.padding,wire i (material i)⟩ t) :
    SendMessage.Published (ramView p t) l i
      ⟨reservation i (sendLength i),i.destination,i.padding,wire i (material i)⟩ := by
  obtain ⟨record,used⟩ := queue_regions q
  unfold SendPacket.RISCV64.Published at h
  rw [record,used,← view_word,← view_word] at h
  obtain ⟨count,header,ep,length,data,pad⟩ := h
  refine ⟨count,header,?_,length,?_,pad⟩
  · intro j
    have value := ep j
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at value
    exact value
  · intro j bound
    have value := data j bound
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at value
    exact value

theorem queue_result (v : l.Valid i) (q : QueueArgs s p l i) (ok : PacketReady (ramView p s) l i)
    (apart : ∀ q, l.actions.Contains q → ¬ privatePhysical p s (p.physical q))
    (distinct : ∀ x y, l.actions.Contains x → l.actions.Contains y → p.physical x = p.physical y → x = y)
    (run : SendPacket.RISCV64.Result p s t i.destination i.padding (wire i (material i))) :
    QueueResult (ramView p s) (ramView p t) l i := by
  unfold SendPacket.RISCV64.Result expected at run
  rw [q.capacity,q.used,← ok.send] at run
  unfold QueueResult
  by_cases room : sendLength i ≤ i.capacity - 24 - i.used
  · have success := queue_fits ok room
    rw [success] at run ⊢
    refine ⟨publish q run.1,?_⟩
    intro a inside unused outside
    obtain ⟨record,used⟩ := queue_regions q
    have sep : ¬ outputPhysical p s (p.physical a) := by
      rintro ⟨b,h,eq⟩
      rw [record,used] at h
      rcases h with write|write
      · have mem : (queueRecord l i (sendLength i)).Contains b := write
        have valid := (queue_record_region v ok room).2.1.2 b mem
        exact outside (distinct b a valid inside eq ▸ mem)
      · have mem : (queueUsed l).Contains b := write
        have valid := (queue_used_region v).2.2 b mem
        exact unused (distinct b a valid inside eq ▸ mem)
    have stable := run.2 _ (apart a inside) sep
    exact congrArg (fun b => Option.getD b 0) stable
  · have short := queue_short ok (Nat.lt_of_not_le room)
    rw [short] at run ⊢
    refine ⟨v.actions.1,?_⟩
    intro a inside
    exact congrArg (fun b => Option.getD b 0) (run _ (apart a inside))

end Discv5.SendMessage.RISCV64
