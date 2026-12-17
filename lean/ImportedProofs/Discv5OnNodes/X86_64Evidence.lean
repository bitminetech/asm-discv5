import ImportedProofs.Discv5OnNodes.Schedule
import ImportedProofs.Discv5OnNodes.X86_64HeaderTrace

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

open OnPong (scalar describe scalar_eq)

def Event.action : Event → Option Action
  | .visit _ area _ _ => some (.consider area)
  | .retire _ _ => some .close
  | _ => none

theorem order_of_calls {ops es} (h : Chain (ChildSafety auth c) ops s es t) :
    es.filterMap Event.action = ops.filterMap (Op.action l i) := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    rw [List.filterMap_cons,List.filterMap_cons,ih]
    cases first <;> rfl

structure Settlement (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) (es : List Event) (v : Cpu) : Prop where
  calls : Chain (ChildSafety auth c) (route i) initial es v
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
  reject : accept i = none → Unchanged l (byteView initial.mem) (byteView v.mem)
  result : Result l i d code (byteView initial.mem) (byteView v.mem)

theorem settled (g : Boundary auth c) {es} (run : Execution c es t) :
    Settlement auth c es t := by
  have result := (g.env.complete.2 _ _ run).2.2
  refine ⟨(protection g run).calls,fun _ => rfl,
    fun r x hit => scalar_eq (g.env.origin.before.decoded.child r x hit).1,
    fun _ ok => accepted ok,
    (order_of_calls (protection g run).calls).trans (route_order l i),?_,result.reject,result⟩
  intro packet ok
  exact ⟨visit_items _ _,visit_bound (accepted ok).2.2.1 g.env.origin.before.decoded.valid⟩

end Discv5.OnNodes.X86_64
