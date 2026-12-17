import ImportedProofs.Discv5OnNodes.Schedule
import ImportedProofs.Discv5OnNodes.RISCV64HeaderTrace

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

open OnPong (scalar describe scalar_eq)

def Event.action : Event → Option Action
  | .visit _ area _ _ => some (.consider area)
  | .retire _ _ => some .close
  | _ => none

theorem order_of_calls {ops es} (h : Chain (ChildSafety c) ops s es t) :
    es.filterMap Event.action = ops.filterMap (Op.action l i) := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    rw [List.filterMap_cons,List.filterMap_cons,ih]
    cases first <;> rfl

structure Settlement (c : Driver p base l i d code initial) (es : List Event) (v : Machine) : Prop where
  calls : Chain (ChildSafety c) (route i) initial es v
  fields : ∀ r, field l i.query r =
    Reference.MsgField.ethlibAddress (OnPong.origin l i.query) (.list i.query.children) r
  scalars : ∀ r : Word, ∀ x, i.query.children[r.toNat]? = some x →
    scalar x = ItemUInt.reference (some (describe x))
  selected : ∀ packet, accept i = some packet →
    i.id.length = 8 ∧ number i.query 1 = some packet.count ∧
    entries i.query = some packet.records ∧ matched i = some packet.request
  order : es.filterMap Event.action = schedule l i.query (reference i)
  records : ∀ packet, accept i = some packet →
    (visits (OnNodes.start i.query) packet.records).map Visit.item = packet.records ∧
    (visits (OnNodes.start i.query) packet.records).length ≤ 1280
  reject : accept i = none → Unchanged l (ramView p initial) (ramView p v)
  result : Result l i d code (ramView p initial) (ramView p v)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t := by
  have result := (g.env.complete.2 _ _ run).2.2
  refine ⟨(protection g run).calls,fun _ => rfl,
    fun r x hit => scalar_eq (g.env.origin.before.decoded.child r x hit).1,
    fun _ ok => accepted ok,
    (order_of_calls (protection g run).calls).trans (route_order l i),?_,result.reject,result⟩
  intro packet ok
  exact ⟨visit_items _ _,visit_bound (accepted ok).2.2.1 g.env.origin.before.decoded.valid⟩

end Discv5.OnNodes.RISCV64
