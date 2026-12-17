import ImportedProofs.Discv5OnNodes.Bridge
import ImportedProofs.Discv5OnNodes.ARM64PairVisit

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}


/-- Public loader text and the entire public record buffer at function entry.
    Neither the current visit's registers nor its memory are compared here. -/
def PublicImage (c : Driver l i d code initial) (other : State) : Prop :=
  ∀ j x, OnNodes.Child i.query j x → ∀ p,
    (NodesRecord.ARM64.deployment (visitLayout l i j x)
      (initial.setPC (childPC initial.pc .nodes_record)) c.image).immutable p →
    (code p ∨ (visitLayout l i j x).record.Contains p) ∧
      initial.mem.read8 p = other.mem.read8 p

theorem Entry.stage_view (g : Entry c) (f : Entry c') (image : PublicImage c other)
    (prior : Context l i d code initial (.visit j x) s)
    (later : Context l i d' code other (.visit j x) s')
    (call : Handoff l code initial s u (childPC initial.pc .nodes_record) (sitePC initial.pc 88))
    (next : Handoff l code other s' u' (childPC other.pc .nodes_record) (sitePC other.pc 88))
    (p : Address)
    (visible : (NodesRecord.ARM64.deployment (visitLayout l i j x) u c.image).immutable p) :
    ¬(visitLayout l i j x).stack.Contains p ∧ u.mem.read8 p = u'.mem.read8 p := by
  obtain ⟨hit,_,loop,_,source⟩ := prior
  obtain ⟨_,_,loop',_,source'⟩ := later
  have valid := loop.geom _ _ hit
  unfold NodesRecord.ARM64.deployment at visible
  rw [call.pc] at visible
  obtain ⟨place,bytes⟩ := image j x hit p visible
  rcases place with text | data
  · have left := (call.frame p (.inl text)).trans
      (g.origin.save.keep g.origin.envelope p text)
    have right := (next.frame p (.inl text)).trans
      (f.origin.save.keep f.origin.envelope p text)
    exact ⟨(borrow_away g.origin.envelope loop.space valid (.inl text)).2,
      left.trans (bytes.trans right.symm)⟩
  · have left := source.staging.keep call.setup.same g.origin.arch j x valid p data
    have right := source'.staging.keep next.setup.same f.origin.arch j x valid p data
    exact ⟨NodesRecord.Layout.record_stack valid p data,
      left.trans ((stage_many _ _ bytes).trans right.symm)⟩

end Discv5.OnNodes.ARM64
