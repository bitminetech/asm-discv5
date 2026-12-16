import ImportedProofs.Discv5SendMessage.RISCV64Encoder
import Equal.Discv5SessionFindRISCV64
import Equal.Discv5SendPacketRISCV64

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.SessionFind.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine}

theorem invoke_find {base : Address} (data : Lookup (ramView p s) l i)
    (work : scratch s = l.scratch.base)
    (id : needle s = l.target.base)
    (ep : endpoint s = l.endpoint.base)
    (entry : SessionFind.RISCV64.Entry p s base) :
    ∃ t trace, SessionFind.RISCV64.Completed base s t trace ∧ trace.length ≤ 153382 ∧
      t.regs.get? .x10 = some (chosen l i) ∧ (ABI s t) ∧
      (∀ e ∈ trace, SessionFind.RISCV64.Granted p s base e) ∧
      (∀ addr, ¬OwnedPhysical p s addr →
        t.mem[addr.toNat]? = s.mem[addr.toNat]?) := by
  obtain ⟨t,tr,run,bound,_⟩ := RISCV64.discv5_session_find.equal.termination p s base entry
  have slot := RISCV64.discv5_session_find.equal.reference p s t base tr entry run
  rw [find_result data work id ep] at slot
  have frame := RISCV64.discv5_session_find.equal.memorySafety p s t base tr entry run
  exact ⟨t,tr,run,bound,slot,RISCV64.discv5_session_find.equal.abi p s t base tr entry run,frame.1,frame.2⟩

theorem invoke_queue {base : Address} (v : l.Valid i) (q : QueueArgs s p l i) (ok : PacketReady (ramView p s) l i)
    (apart : ∀ q, l.actions.Contains q → ¬ SendPacket.RISCV64.privatePhysical p s (p.physical q))
    (distinct : ∀ x y, l.actions.Contains x → l.actions.Contains y → p.physical x = p.physical y → x = y)
    (entry : SendPacket.RISCV64.Entry p i.capacity s base) :
    ∃ t trace, SendPacket.RISCV64.Completed base s t trace ∧ trace.length ≤ 18000 ∧
      QueueResult (ramView p s) (ramView p t) l i ∧
      SendPacket.RISCV64.Result p s t i.destination i.padding (wire i (material i)) ∧
      (t.regs.get? .PC = some (LogDistance.RISCV64.link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    ∀ j < 13, Bucket.RISCV64.savedGpr t j = Bucket.RISCV64.savedGpr s j) := by
  obtain ⟨t,tr,run,bound,_⟩ := RISCV64.discv5_send_packet.equal.termination p i.capacity s base entry
  have result := RISCV64.discv5_send_packet.equal.reference p i.capacity s base t tr _ _ _ entry q.bytes run
  exact ⟨t,tr,run,bound,queue_result v q ok apart distinct result,result,
    RISCV64.discv5_send_packet.equal.abi p i.capacity s base t tr entry run⟩

end Discv5.SendMessage.RISCV64
