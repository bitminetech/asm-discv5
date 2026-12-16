import ImportedProofs.Discv5SendMessage.X86_64Encoder
import Equal.Discv5SessionFindX86_64
import Equal.Discv5SendPacketX86_64

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.SessionFind.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : Cpu}

theorem invoke_find {g} (data : Lookup (byteView s.mem) l i)
    (work : s.regs.rdi = l.scratch.base)
    (id : s.regs.rsi = l.target.base)
    (ep : s.regs.rdx = l.endpoint.base)
    (entry : SessionFind.X86_64.Entry g s) :
    ∃ t trace, SessionFind.X86_64.Completed s t trace ∧ trace.length ≤ 155414 ∧
      t.regs.rax = chosen l i ∧ (ABI s t) ∧
      (∀ e ∈ trace, SessionFind.X86_64.Granted g s e) ∧
      (∀ addr, ¬(SessionFind.X86_64.stack s).Contains addr →
        t.mem.read addr = s.mem.read addr) := by
  obtain ⟨t,tr,run,bound,_⟩ := X86_64.discv5_session_find.equal.termination g s entry
  have slot := X86_64.discv5_session_find.equal.reference g s t tr entry run
  rw [find_result data work id ep] at slot
  have frame := X86_64.discv5_session_find.equal.memorySafety g s t tr entry run
  exact ⟨t,tr,run,bound,slot,X86_64.discv5_session_find.equal.abi g s t tr entry run,frame.1,frame.2⟩

theorem invoke_queue {g} (v : l.Valid i) (q : QueueArgs s l i) (ok : PacketReady (byteView s.mem) l i)
    (apart : ∀ q, l.actions.Contains q → ¬ SendPacket.X86_64.LocalWrite s q)
    (entry : SendPacket.X86_64.Entry g i.capacity s) :
    ∃ t trace, SendPacket.X86_64.Completed s t trace ∧ trace.length ≤ 2740 ∧
      QueueResult (byteView s.mem) (byteView t.mem) l i ∧
      SendPacket.X86_64.Result s t i.destination i.padding (wire i (material i)) ∧
      (t.ms = none ∧ t.rip = NodeAdd.X86_64.continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r) := by
  obtain ⟨t,tr,run,bound,_⟩ := X86_64.discv5_send_packet.equal.termination g i.capacity s entry
  have result := X86_64.discv5_send_packet.equal.reference g i.capacity s t tr _ _ _ entry q.bytes run
  exact ⟨t,tr,run,bound,queue_result v q ok apart result,result,
    X86_64.discv5_send_packet.equal.abi g i.capacity s t tr entry run⟩

end Discv5.SendMessage.X86_64
