import ImportedProofs.Discv5OnFindNode.Release
import ImportedProofs.Discv5OnFindNode.RISCV64Trace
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem release_all (same : Comparable c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Releases l i d d' (ramView p initial) (ramView p other) (ramView p t) (ramView p t') := by
  obtain ⟨first,_,result⟩ := g.complete.2 _ _ left
  obtain ⟨second,_,result'⟩ := g'.complete.2 _ _ right
  unfold Releases dispatch
  cases eq : selected i with
  | none =>
    rw [Outcome,eq] at result result'
    exact ⟨result,result'⟩
  | some ys =>
    obtain ⟨_,_,_,_,one,leave⟩ := last_send eq first
    obtain ⟨_,_,_,_,two,leave'⟩ := last_send eq second
    cases leave with
    | body restore =>
      cases leave' with
      | body restore' =>
        cases one with
        | @send _ u _ _ h _ keep en run =>
          cases two with
          | @send _ u' _ _ h' _ keep' en' run' =>
            have pub := send_public same h h'
            have out := links.pack.disclosure
              p (childPC base .nodes_pack) l d d' _ (borrow l code) c.send c'.send u u' 1 en en' pub _ _ _ _ run run'
            rw [restore rfl,restore' rfl]
            exact ⟨_,_,keep,keep',out⟩

end Discv5.OnFindNode.RISCV64
