import ImportedProofs.Discv5OnNodes.Key
import ImportedProofs.Discv5OnNodes.RISCV64Quiet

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

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

def Context (l : Layout) (i : Input) (d : SendMessage.Input) (code : Address → Prop)
    (p : Placement) (initial : Machine) : OnNodes.Op → Machine → Prop
  | .visit j x, s => OnNodes.Child i.query j x ∧ Scanned l i d code (ramView p initial) (reader p s) (ramView p s) j
  | .retire, s => Counted l i d code (ramView p initial) (reader p s) (ramView p s) ∧ (response i).extend = none
  | _, _ => True

theorem Entry.refined (g : Entry c) {es} (run : Execution c es t) :
    Chain (fun op s e t => Audit c op s e t ∧ (Reached c op s ∧
        (match op with | .visit j x => Inv p base l i d code initial (.visit j x) s | _ => True)) ∧ Context l i d code p initial op s)
      (route i) initial es t := by
  have rules : Rules (Step c)
      (fun op s e t => Audit c op s e t ∧ (Reached c op s ∧
        (match op with | .visit j x => Inv p base l i d code initial (.visit j x) s | _ => True)) ∧ Context l i d code p initial op s)
      (Edge i) (route i) initial (Inv p base l i d code initial) := by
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

theorem Entry.visit_source (g : Entry c)
    (prior : Context l i d code p initial (.visit j x) s)
    (call : Handoff p base l code initial s u (childPC base .nodes_record) (sitePC base 93))
    (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u c.image) :
    e.request = sought (reader p initial) (ramView p initial) l i ∧
    (ramView p u).read64 ((visitLayout l i j x).item.base+8#64) =
      (ramView p initial).read64 ((visitLayout l i j x).item.base+8#64) := by
  obtain ⟨_,amount,loop,_,source⟩ := prior
  have kept := source.source.below loop.space.valid loop.selected call.setup.same
  have now := loop.keep (record_views p u) call.setup.same
  have eq := kept.sought_eq e.valid (record_views p initial) (record_views p u)
    (g.rows loop.selected).1 now.sources
  exact ⟨(request_at e).trans eq,kept.offset e.valid⟩

end Discv5.OnNodes.RISCV64
