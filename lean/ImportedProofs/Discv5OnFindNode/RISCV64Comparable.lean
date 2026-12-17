import ImportedProofs.Discv5OnFindNode.RISCV64Contract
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

open Discv5.Bucket.RISCV64 (slotAddress)

structure Comparable (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other) : Prop where
  stack : stackPointer initial = stackPointer other
  offsets : ∀ j z, OnFindNode.Child i.query j z →
    (describe z).kind = 1#64 → (describe z).length.toNat ≤ 8 →
    OnFindNode.start (ramView p initial) (location l i.query j) =
      OnFindNode.start (ramView p other) (location l i.query j)
  measure : ∀ n g, (.emit n g) ∈ NodesPack.script 0 (measure l i) →
    SendMessage.PublicChoice (NodesPack.feed d (measure l i) n) (NodesPack.feed d' (measure l i) n) ∧
    (c.measure n).bind = (c'.measure n).bind
  send : ∀ n g, (.emit n g) ∈ NodesPack.script 1 (response l i) →
    SendMessage.PublicChoice (NodesPack.feed d (response l i) n) (NodesPack.feed d' (response l i) n) ∧
    (c.send n).bind = (c'.send n).bind

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace base initial) = (startTrace base other) ∧
    (exitTrace initial base) = (exitTrace other base) := by
  have ptr := same.stack
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  refine ⟨?_,?_⟩
  · rw [startTrace,startTrace,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]


theorem measure_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .nodes_pack) (sitePC base 116))
    (h' : Handoff p base l code other s' u' (childPC base .nodes_pack) (sitePC base 116)) :
    NodesPack.RISCV64.Comparable 0 c.measure c'.measure u u' :=
  ⟨same.measure,by rw [stackPointer,stackPointer,h.sp,h'.sp]⟩

theorem send_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .nodes_pack) (sitePC base 121))
    (h' : Handoff p base l code other s' u' (childPC base .nodes_pack) (sitePC base 121)) :
    NodesPack.RISCV64.Comparable 1 c.send c'.send u u' :=
  ⟨same.send,by rw [stackPointer,stackPointer,h.sp,h'.sp]⟩

end Discv5.OnFindNode.RISCV64
