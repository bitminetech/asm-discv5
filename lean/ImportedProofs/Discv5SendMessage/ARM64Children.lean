import ImportedProofs.Discv5SendMessage.ARM64Encoder
import Equal.Discv5SessionFindARM64
import Equal.Discv5SendPacketARM64

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.SessionFind.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : State}

theorem invoke_find (data : Lookup s.mem l i)
    (work : s.readReg64 .x0 = l.scratch.base)
    (id : s.readReg64 .x1 = l.target.base)
    (ep : s.readReg64 .x2 = l.endpoint.base)
    (entry : SessionFind.ARM64.Entry s) :
    ∃ t trace, SessionFind.ARM64.Completed s t trace ∧ trace.length ≤ 121113 ∧
      t.readReg64 .x0 = chosen l i ∧ (t.pc = returnPC s ∧ t.sp = s.sp ∧ keptMachine t = keptMachine s ∧
    ∀ r, preservedRegister r = true → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ e ∈ trace, SessionFind.ARM64.Granted s e) ∧
      (∀ addr, ¬(SessionFind.ARM64.stack s).Contains addr →
        t.mem.cells addr = s.mem.cells addr) := by
  obtain ⟨t,tr,run,bound,_⟩ := ARM64.discv5_session_find.equal.termination s entry
  have slot := ARM64.discv5_session_find.equal.reference s t tr entry run
  rw [find_result data work id ep] at slot
  have frame := ARM64.discv5_session_find.equal.memorySafety s t tr entry run
  exact ⟨t,tr,run,bound,slot,ARM64.discv5_session_find.equal.abi s t tr entry run,frame.1,frame.2.1⟩

theorem invoke_queue (v : l.Valid i) (q : QueueArgs s l i) (ok : PacketReady s.mem l i)
    (apart : ∀ q, l.actions.Contains q → ¬ SendPacket.ARM64.LocalWrite s q)
    (entry : SendPacket.ARM64.Entry i.capacity s) :
    ∃ t trace, SendPacket.ARM64.Completed s t trace ∧ trace.length ≤ SendPacket.ARM64.executionBound s ∧
      QueueResult s.mem t.mem l i ∧
      SendPacket.ARM64.Result s t i.destination i.padding (wire i (material i)) ∧
      (t.status = .Running ∧ t.pc = Bucket.ARM64.continuation s ∧ t.sp = s.sp ∧
    ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨t,tr,run,bound,_⟩ := ARM64.discv5_send_packet.equal.termination i.capacity s entry
  have result := ARM64.discv5_send_packet.equal.reference i.capacity s t tr _ _ _ entry q.bytes run
  exact ⟨t,tr,run,bound,queue_result v q ok apart result,result,
    ARM64.discv5_send_packet.equal.abi i.capacity s t tr entry run⟩

end Discv5.SendMessage.ARM64
