import ImportedProofs.Discv5OnNodes.RISCV64ReadItem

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

open NodesRecord (Descriptor total)

variable {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image}
  {f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base t image}
  {ha hb : NodesRecord.RISCV64.History (visitLayout l i j x)}
  {u w : Machine}

/-- Full wrapper equality with a paired decoder call for live records.
    Discarded lists need only agree on length. -/
structure RecordTrace (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image) (f : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base t image)
    (ha hb : NodesRecord.RISCV64.History (visitLayout l i j x)) : Prop where
  wrapper : (ha.wrapper s base e.request) = (hb.wrapper t base f.request)
  nested : NodesRecord.RISCV64.PairedTrace e f ha hb ∨
    ∃ d b, ha = .large d ∧ hb = .large b ∧ d.length = b.length
  visible : NodesRecord.RISCV64.disclosed e = NodesRecord.RISCV64.disclosed f
  shared : (∃ h u w, NodesRecord.RISCV64.Run e h u ∧ NodesRecord.RISCV64.Run f h w ∧
      h.wrapper s base e.request = h.wrapper t base f.request) ∨
    ∃ d b, ha = .large d ∧ hb = .large b ∧ d.length = b.length

theorem large_trace {d b : Descriptor (visitLayout l i j x)}
    (first : e.item = some d) (second : f.item = some b)
    (big : 300 < (total d.length).toNat) (len : d.length = b.length)
    (left : NodesRecord.RISCV64.Run e ha u) (right : NodesRecord.RISCV64.Run f hb w) :
    RecordTrace e f ha hb := by
  have eq := NodesRecord.RISCV64.wrapper_trace e f e.request ha
  have firstHistory := over_limit first big left
  have secondHistory := over_limit second (by rw [← len]; exact big) right
  subst ha hb
  refine ⟨eq.trans ?_,.inr ⟨d,b,rfl,rfl,len⟩,?_,.inr ⟨d,b,rfl,rfl,len⟩⟩
  · simp only [NodesRecord.RISCV64.History.wrapper,len]
  · exact (NodesRecord.RISCV64.Dropped.disclosure (e := e) left.correct.matchesReference).trans
      (NodesRecord.RISCV64.Dropped.disclosure (e := f) right.correct.matchesReference).symm

theorem bytes_trace (first : e.item = none) (second : f.item = none)
    (left : NodesRecord.RISCV64.Run e ha u) (right : NodesRecord.RISCV64.Run f hb w) :
    RecordTrace e f ha hb := by
  have eq := NodesRecord.RISCV64.wrapper_trace e f e.request ha
  have one : ha = .bytes := by
    cases left with
    | bytes => rfl
    | large hit | rejected hit | checked hit => rw [first] at hit; contradiction
  have two : hb = .bytes := by
    cases right with
    | bytes => rfl
    | large hit | rejected hit | checked hit => rw [second] at hit; contradiction
  subst ha hb
  refine ⟨eq,.inl .bytes,?_,.inl ⟨_,_,_,left,right,eq⟩⟩
  exact (NodesRecord.RISCV64.Dropped.disclosure (e := e) left.correct.matchesReference).trans
    (NodesRecord.RISCV64.Dropped.disclosure (e := f) right.correct.matchesReference).symm

end Discv5.OnNodes.RISCV64
