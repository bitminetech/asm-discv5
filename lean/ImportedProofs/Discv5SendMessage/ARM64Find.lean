import ImportedProofs.Discv5SendMessage.Queue
import Proofs.Discv5SendMessageARM64Route
import Requirements.Discv5SessionFindARM64

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.SessionFind.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : State}

theorem find_result (data : Lookup s.mem l i)
    (work : s.readReg64 .x0 = l.scratch.base)
    (id : s.readReg64 .x1 = l.target.base)
    (ep : s.readReg64 .x2 = l.endpoint.base) :
    resultAddress s = chosen l i := by
  have tableAddr : table s = l.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
    unfold table context
    rw [work]
    exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state
  have slots : ∀ k, slotData s k = tableSlot s.mem (l.slot k).base := by
    intro k
    unfold slotData slotAddress readSlot
    rw [tableAddr,slot_address]
    dsimp only [tableSlot,SessionFind.identifierOffset]
    simp only [BitVec.add_zero]
    rfl
  have req : request s = fun k => s.mem.read8 (l.target.base+BitVec.ofNat 64 k) := by
    funext k
    unfold request needle
    rw [id]

  have dest : endpointBytes s = fun k => s.mem.read8 (l.endpoint.base+BitVec.ofNat 64 k) := by
    funext k
    unfold endpointBytes endpoint
    rw [ep]

  unfold resultAddress
  rw [funext slots,req,dest,table_result data,tableAddr]
  unfold chosen slotAddress
  simp only [slot_address]

end Discv5.SendMessage.ARM64
