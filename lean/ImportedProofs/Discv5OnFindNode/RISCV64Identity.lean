import ImportedProofs.Discv5OnFindNode.Octets
import ImportedProofs.Discv5OnFindNode.RISCV64Pass
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open LogDistance.RISCV64 (readNodeId nodePrefix)

theorem identity_prefix {q : Address} {id : LogDistance.NodeId}
    (h : Identified (ramView p s) q id) (pos len : Nat) (size : pos + len = 32) :
    nodePrefix (view p s) q pos len = id.extractLsb' 0 (len*8) := by
  induction len generalizing pos with
  | zero => apply BitVec.eq_of_getLsbD_eq; intro n hn; omega
  | succ len ih =>
    have octet : LogDistance.RISCV64.idByte (view p s) q pos = id.extractLsb' (len * 8) 8 := by
      rw [show len = 31-pos by omega]
      exact h pos (by omega)
    rw [nodePrefix,octet,ih (pos+1) (by omega),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
    have eq : 8+len*8 = (len+1)*8 := by omega
    generalize 8+len*8 = m at eq ⊢
    rw [eq,BitVec.setWidth_eq]

theorem identity_value {q : Address} {id : LogDistance.NodeId}
    (h : Identified (ramView p s) q id) : readNodeId (view p s) q = id := by
  rw [readNodeId,identity_prefix h 0 32 rfl]
  exact BitVec.extractLsb'_eq_self

end Discv5.OnFindNode.RISCV64
