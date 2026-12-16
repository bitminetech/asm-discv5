import ImportedProofs.Discv5SendMessage.Queue
import Proofs.Discv5SendMessageRISCV64Route
import Requirements.Discv5SessionFindRISCV64
import ImportedProofs.Discv5PacketEncode.RISCV64Span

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

theorem find_result (data : Lookup (ramView p s) l i)
    (work : scratch s = l.scratch.base)
    (id : needle s = l.target.base)
    (ep : endpoint s = l.endpoint.base) :
    resultAddress p s = chosen l i := by
  have tableAddr : table p s = l.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
    unfold table statePointer context
    rw [work,← view_word]
    exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state
  have slots : ∀ k, slotData p s k = tableSlot (ramView p s) (l.slot k).base := by
    intro k
    unfold slotData slotAddress
    rw [tableAddr,slot_address]
    dsimp only [tableSlot]
    rw [← view_word,BitVec.add_zero]
    rfl
  have req : request p s = fun k => (ramView p s).read8 (l.target.base+BitVec.ofNat 64 k) := by
    funext k
    unfold request
    rw [id]
    rfl
  have dest : endpointBytes p s = fun k => (ramView p s).read8 (l.endpoint.base+BitVec.ofNat 64 k) := by
    funext k
    unfold endpointBytes
    rw [ep]
    rfl
  unfold resultAddress
  rw [funext slots,req,dest,table_result data,tableAddr]
  unfold chosen slotAddress
  simp only [slot_address]

end Discv5.SendMessage.RISCV64
