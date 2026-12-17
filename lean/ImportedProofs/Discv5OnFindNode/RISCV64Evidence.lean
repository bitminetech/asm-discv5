import ImportedProofs.Discv5OnFindNode.RISCV64Disclose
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

structure Settlement (c : Driver p base l i d code initial) (es : List Event) (v : Machine) : Prop where
  calls : Chain (ChildSafety c) (route i) initial es v
  field : field l i.query = Reference.MsgField.ethlibAddress (origin l i.query) (.list i.query.children) 1
  scalars : ∀ j z, OnFindNode.Child i.query j z →
    scalar z = ItemUInt.reference (some (describe z))
  unique : ∀ ds, accepted i.query = some ds → Valid ds
  selection : selected i = (accepted i.query).map (select i.table)
  capacity : ((selected i).getD []).length ≤ 16
  rejection : selected i = none → replyOps i = [] ∧ dispatch l i d = [] ∧
    Preserved l (ramView p initial) (ramView p v)
  count : ∀ ys, selected i = some ys →
    (dispatch l i d).length = packets l i ∧ 1 ≤ packets l i ∧ packets l i ≤ 6
  total : ∀ g ∈ NodesPack.reference (response l i),
    g.total.toNat = (NodesPack.reference (response l i)).length ∧ g.id = i.id ∧ g.source = i.source
  wire : List.Forall₂ (fun (g : NodesSend.Request) (x : SendMessage.Input) =>
      (NodesSend.message g).encode.map MsgFinish.nativeBytes =
        .ok (MsgFinish.nativeBytes x.plaintext))
    (NodesPack.reference (response l i)) (NodesPack.batch d (NodesPack.reference (response l i)))
  result : Outcome l i d (ramView p initial) (ramView p v)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t := by
  have ok := g.env.origin.before.well
  have result := (g.env.complete.2 _ _ run).2.2
  refine ⟨(protection g run).calls,rfl,fun _ _ child => scalar_eq (Child.small ok child),
    fun _ hit => accepted_valid hit,selected_eq i,selected_size i,?_,?_,announced ok,
    NodesPack.batch_ethlib (show NodesPack.Ready (response l i) from ready ok _) d,result⟩
  · intro bad
    rw [Outcome,bad] at result
    exact ⟨reject_route i bad,by rw [dispatch,bad],result⟩
  · intro ys chosen
    refine ⟨?_,packet_count ok⟩
    simp [dispatch,chosen,NodesPack.orders,NodesPack.batch_size,response_count]

end Discv5.OnFindNode.RISCV64
