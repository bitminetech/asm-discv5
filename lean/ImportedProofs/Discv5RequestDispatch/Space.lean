import ImportedProofs.Discv5RequestDispatch.Table
import ImportedProofs.Discv5Reply.Space

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Reply (upper upper_pos loan)

structure Space (l : Layout) (i : Input) (code : Address → Prop) : Prop where
  offset : l.messageOffset = 24
  valid : l.Valid i
  top : l.sp.toNat + l.linkBytes + (upper l).bytes ≤ 2^64
  frame : ∀ q, (upper l).Contains q →
    ¬ l.stateArea.Contains q ∧ ¬ l.scratch.Contains q ∧ ¬ l.actions.Contains q
  text : ∀ q, code q → ¬ (upper l).Contains q ∧ ¬ privateArea l q

def native (r : Region) : Discv5.Baseline.Region := ⟨r.base,r.bytes⟩
def window (l : Layout) (off n : Nat) := atOffset l.scratch off n
def span (l : Layout) (j : Nat) := atOffset l.stateArea (233136+152*j) 146
def stackAt (l : Layout) (off n : Nat) : Region := ⟨l.sp - BitVec.ofNat 64 off,n⟩

def sources (l : Layout) (j : Nat) :=
  [native (span l j),native (window l 8 8),native (sequence l)]
def outputs (l : Layout) (d : Nat) :=
  [native (stackAt l d d),native (stackAt l (d+d) d),
   native (window l 11016 37),native (window l 5472 1304)]

variable {l : Layout} {i : Input} {code : Address → Prop} {j d : Nat}

namespace Space
variable (g : Space l i code)
include g

theorem upper_base : (upper l).base.toNat = l.sp.toNat + l.linkBytes := by
  have hi := g.top
  have pos := upper_pos l
  change (l.sp + BitVec.ofNat 64 l.linkBytes).toNat = _
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem upper_valid : (upper l).Valid := by
  have h := g.top
  rw [← g.upper_base] at h
  exact h

theorem apart : (upper l).Disjoint l.stack := by
  have lo : l.stack.base.toNat = l.sp.toNat - l.depth :=
    Layout.stack_start g.valid (Nat.le_refl _)
  have n : l.stack.bytes = l.depth + l.linkBytes := rfl
  have up := g.upper_base
  have fit := g.valid.stackRoom
  intro q h
  unfold Region.Contains at h
  omega

theorem separate : CodeSeparate l (loan l code) := by
  intro q hit
  rcases hit with text|saved
  · exact (g.text q text).2
  obtain ⟨a,b,c⟩ := g.frame q saved
  rintro (st|state|scratch|actions)
  · exact g.apart q ⟨saved,st⟩
  · exact a state
  · exact b scratch
  · exact c actions

theorem end_work : l.scratch.base.toNat + MsgFinish.payloadOffset + 37 < 2^64 := by
  have room := g.valid.room
  have ok := g.valid.scratch.1
  unfold Region.Valid at ok
  unfold MsgFinish.payloadOffset
  omega

theorem selected (k : Fin 32) : Space (selectSlot l k) i code :=
  ⟨g.offset,selected_valid g.valid k,g.top,g.frame,g.text⟩

theorem packet {w : Wire} (h : w.Valid) : Space l (w.packet i) code :=
  ⟨g.offset,w.valid_packet h g.valid g.offset,g.top,g.frame,g.text⟩

theorem stackAt_in {off n : Nat} (lower : off ≤ l.depth) (upper : n ≤ off+l.linkBytes) :
    Within (stackAt l off n) l.stack := by
  have a := Layout.stack_start g.valid lower
  have b : l.stack.base.toNat = l.sp.toNat - l.depth := Layout.stack_start g.valid (Nat.le_refl _)
  have size : l.stack.bytes = l.depth + l.linkBytes := rfl
  have room := g.valid.stackRoom
  have hi := g.valid.stackTop
  constructor
  · change (l.sp - BitVec.ofNat 64 off).toNat + n ≤ 2^64
    omega
  · intro q inside
    simp only [Region.Contains,stackAt] at *
    omega

theorem stack_gap (room : d+d ≤ l.depth) :
    (native (stackAt l d d)).Disjoint (native (stackAt l (d+d) d)) := by
  have a := Layout.stack_start g.valid (show d ≤ l.depth by omega)
  have b := Layout.stack_start g.valid room
  have low := g.valid.stackRoom
  intro q h k
  simp only [Baseline.Region.Contains,native,stackAt] at *
  omega

theorem stack_below (room : d+d ≤ l.depth) {off : Nat} (fit : off = d ∨ off = d+d) :
    (native (stackAt l 0 l.linkBytes)).Disjoint (native (stackAt l off d)) := by
  have a := Layout.stack_start g.valid (show off ≤ l.depth by omega)
  have low := g.valid.stackRoom
  intro q h k
  simp only [Baseline.Region.Contains,native,stackAt,BitVec.sub_zero] at *
  omega

theorem input_valid (fit : j < 32) : ∀ r ∈ sources l j, r.Valid := by
  have len : l.stateArea.bytes = 245392 := rfl
  have enough := g.valid.room
  have req : Within (span l j) l.stateArea := offset_within g.valid.state.1 (by omega) (by decide)
  have ptr : Within (window l 8 8) l.scratch := offset_within g.valid.scratch.1 (by omega) (by decide)
  intro r mem
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact req.1
  · exact ptr.1
  · exact (seq_inside g.valid).1

theorem scratch_inside {off n : Nat} (fit : off+n ≤ 65536) (pos : 0 < n) :
    Within (window l off n) l.scratch :=
  offset_within g.valid.scratch.1 (fit.trans g.valid.room) pos

theorem output_owned (room : d+d ≤ l.depth) :
    ∀ r ∈ outputs l d, ∀ q, r.Contains q → privateArea l q := by
  intro r mem q h
  simp only [outputs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact .inl ((g.stackAt_in (off := d) (n := d) (by omega) (by omega)).2 q h)
  · exact .inl ((g.stackAt_in (off := d+d) (n := d) room (by omega)).2 q h)
  · exact .inr (.inr (.inl ((g.scratch_inside (off := 11016) (n := 37) (by decide) (by decide)).2 q h)))
  · exact .inr (.inr (.inl ((g.scratch_inside (off := 5472) (n := 1304) (by decide) (by decide)).2 q h)))

end Space
end Discv5.RequestDispatch
