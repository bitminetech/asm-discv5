import ImportedProofs.Discv5OnNodes.X86_64ReadItem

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

open NodesRecord (Descriptor total)

variable {e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image}
  {f : NodesRecord.X86_64.Entry (visitLayout l i j x) t image}
  {ha hb : NodesRecord.X86_64.History (visitLayout l i j x)}
  {u w : Cpu}

/-- Full wrapper equality with a paired decoder call for live records.
    Discarded lists need only agree on length. -/
structure RecordTrace (e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image) (f : NodesRecord.X86_64.Entry (visitLayout l i j x) t image)
    (ha hb : NodesRecord.X86_64.History (visitLayout l i j x)) : Prop where
  wrapper : (ha.wrapper s e.request) = (hb.wrapper t f.request)
  nested : NodesRecord.X86_64.PairedTrace e f ha hb ∨
    ∃ d b, ha = .large d ∧ hb = .large b ∧ d.length = b.length
  visible : NodesRecord.X86_64.disclosed e = NodesRecord.X86_64.disclosed f
  shared : (∃ h u w, NodesRecord.X86_64.Run e h u ∧ NodesRecord.X86_64.Run f h w ∧
      h.wrapper s e.request = h.wrapper t f.request) ∨
    ∃ d b, ha = .large d ∧ hb = .large b ∧ d.length = b.length

theorem large_trace (pc : s.rip = t.rip) {d b : Descriptor (visitLayout l i j x)}
    (first : e.item = some d) (second : f.item = some b)
    (big : 300 < (total d.length).toNat) (len : d.length = b.length)
    (left : NodesRecord.X86_64.Run e ha u) (right : NodesRecord.X86_64.Run f hb w) :
    RecordTrace e f ha hb := by
  have eq := NodesRecord.X86_64.wrapper_trace e f pc e.request ha
  have firstHistory := over_limit first big left
  have secondHistory := over_limit second (by rw [← len]; exact big) right
  subst ha hb
  refine ⟨eq.trans ?_,.inr ⟨d,b,rfl,rfl,len⟩,?_,.inr ⟨d,b,rfl,rfl,len⟩⟩
  · simp only [NodesRecord.X86_64.History.wrapper,len]
  · exact (NodesRecord.X86_64.Dropped.disclosure (e := e) left.correct.matchesReference).trans
      (NodesRecord.X86_64.Dropped.disclosure (e := f) right.correct.matchesReference).symm

theorem bytes_trace (pc : s.rip = t.rip) (first : e.item = none) (second : f.item = none)
    (left : NodesRecord.X86_64.Run e ha u) (right : NodesRecord.X86_64.Run f hb w) :
    RecordTrace e f ha hb := by
  have eq := NodesRecord.X86_64.wrapper_trace e f pc e.request ha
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
  exact (NodesRecord.X86_64.Dropped.disclosure (e := e) left.correct.matchesReference).trans
    (NodesRecord.X86_64.Dropped.disclosure (e := f) right.correct.matchesReference).symm

end Discv5.OnNodes.X86_64
