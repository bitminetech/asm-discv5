import ImportedProofs.Discv5SendMessage.Queue
import Proofs.Discv5SendMessageX86_64Route
import Requirements.Discv5SessionFindX86_64
import ImportedProofs.Discv5PacketEncode.X86_64Views

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.SessionFind.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : Cpu}

theorem find_result (data : Lookup (byteView s.mem) l i)
    (work : s.regs.rdi = l.scratch.base)
    (id : s.regs.rsi = l.target.base)
    (ep : s.regs.rdx = l.endpoint.base) :
    resultAddress s = chosen l i := by
  have tableAddr : table s = l.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
    unfold table context
    rw [work,byteView_read64]
    exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state
  have slots : ∀ k, slotData s k = tableSlot (byteView s.mem) (l.slot k).base := by
    intro k
    unfold slotData slotAddress
    rw [tableAddr,slot_address]
    dsimp only [tableSlot]
    rw [byteView_read64,BitVec.add_zero]
    rfl
  have req : request s = fun k => (byteView s.mem).read8 (l.target.base+BitVec.ofNat 64 k) := by
    funext k
    unfold request needle
    rw [id]
    rfl
  have dest : endpointBytes s = fun k => (byteView s.mem).read8 (l.endpoint.base+BitVec.ofNat 64 k) := by
    funext k
    unfold endpointBytes endpoint
    rw [ep]
    rfl
  unfold resultAddress
  rw [funext slots,req,dest,table_result data,tableAddr]
  unfold chosen slotAddress
  simp only [slot_address]

end Discv5.SendMessage.X86_64
