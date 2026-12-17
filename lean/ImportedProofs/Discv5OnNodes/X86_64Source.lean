import ImportedProofs.Discv5OnNodes.Key
import ImportedProofs.Discv5OnNodes.X86_64Quiet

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

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

def Context (l : Layout) (i : Input) (d : SendMessage.Input) (code : Address → Prop)
    (initial : Cpu) : OnNodes.Op → Cpu → Prop
  | .visit j x, s => OnNodes.Child i.query j x ∧ Scanned l i d code (byteView initial.mem) (reader s) (byteView s.mem) j
  | .retire, s => Counted l i d code (byteView initial.mem) (reader s) (byteView s.mem) ∧ (response i).extend = none
  | _, _ => True

theorem Entry.refined (g : Entry auth c) {es} (run : Execution c es t) :
    Chain (fun op s e t => Audit auth c op s e t ∧ (Reached c op s ∧
        (match op with | .visit j x => Inv l i d code initial (.visit j x) s | _ => True)) ∧ Context l i d code initial op s)
      (route i) initial es t := by
  have rules : Rules (Step c)
      (fun op s e t => Audit auth c op s e t ∧ (Reached c op s ∧
        (match op with | .visit j x => Inv l i d code initial (.visit j x) s | _ => True)) ∧ Context l i d code initial op s)
      (Edge i) (route i) initial (Inv l i d code initial) := by
    intro ph op next edge s before w
    have h := g.rules _ _ _ edge _ before w
    refine ⟨h.1,?_⟩
    intro e u path
    obtain ⟨audit,after⟩ := h.2 _ _ path
    refine ⟨⟨audit,⟨before,?_⟩,?_⟩,after⟩
    · cases edge <;> first | exact w | trivial
    cases edge with
    | visit _ _ hit => exact ⟨hit,w.2.1⟩
    | retire => exact ⟨w.2.1,w.2.2.2⟩
    | _ => trivial
  exact ((rules.complete (program_path i) rfl).2 _ _ run).1

theorem Entry.visit_source (g : Entry auth c)
    (prior : Context l i d code initial (.visit j x) s)
    (call : Handoff l code initial s u (childPC initial.rip .nodes_record) (sitePC initial.rip 70))
    (e : NodesRecord.X86_64.Entry (visitLayout l i j x) u c.image) :
    e.request = sought (reader initial) (byteView initial.mem) l i ∧
    (byteView u.mem).read64 ((visitLayout l i j x).item.base+8#64) =
      (byteView initial.mem).read64 ((visitLayout l i j x).item.base+8#64) := by
  obtain ⟨_,amount,loop,_,source⟩ := prior
  have kept := source.source.below loop.space.valid loop.selected call.setup.same
  have now := loop.keep (record_views u) call.setup.same
  have eq := kept.sought_eq e.valid (record_views initial) (record_views u)
    (g.rows loop.selected).1 now.sources
  exact ⟨(request_at e).trans eq,kept.offset e.valid⟩

end Discv5.OnNodes.X86_64
