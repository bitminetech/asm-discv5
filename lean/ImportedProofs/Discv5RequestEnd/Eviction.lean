import ImportedProofs.Discv5RequestEnd.Loans

namespace Discv5.RequestEnd
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart)
open Crypto.Baseline (Address Region)
open LookupAdvance (StateAt Identified Peers LookupEdit lookupArea candidateArea lookup_inside
  Header Remaining flagArea nodeArea headArea flag_in node_in head_in flag_base Unchanged)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Peers} {d : SendMessage.Input}
  {m n t : Memory} {code : Address → Prop} {j : Fin 16} {k : Fin 4}

open LookupStart (reserve borrow)
open Reference.NodeRemove (promoted stores scan_index promoteStores)
variable {a : Nat} {q : Address} {r : Fin 32}

theorem node_index (base : i.nodes = l.state + 2096) (v : l.Valid d)
    (small : a < NodeFind.slotCount) :
    ((peerBase i a).toNat - i.nodes.toNat) / Reference.NodeCount.slotSize = a := by
  have fit : a < 442 := small
  have len : l.stateArea.bytes = 245392 := rfl
  have slot : (nodeAreaAt l a).base.toNat = l.state.toNat+(2096+448*a) :=
    SendMessage.offset_nat (n := 448) v.state.1 (by omega) (by decide)
  have root : (l.state+2096).toNat = l.state.toNat+2096 :=
    SendMessage.offset_nat (off := 2096) (n := 1) v.state.1 (by omega) (by decide)
  rw [← node_address base,slot,base,root]
  change _ / 448 = a
  omega

theorem scratch_area (v : l.Valid d) :
    Within (⟨l.scratch.base,32⟩ : Region) l.scratch := by
  have area := offset_within (off := 0) (n := 32) v.scratch.1
    (by have := v.room; omega) (by decide)
  simpa only [atOffset,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using area

def Cell (l : Layout) (q : Address) (n : Nat) :=
  Within (⟨q,n⟩ : Region) l.stateArea

inductive Permitted (l : Layout) (i : Input) : Store → Prop where
  | byte {q v} (area : Cell l q 1) : Permitted l i (.byte q v)
  | word {a v} (small : a < NodeFind.slotCount) (area : Cell l (peerBase i a+128) 8) :
      Permitted l i (.word (peerBase i a+128) v)

theorem eviction_cells (base : i.nodes = l.state+2096) (v : l.Valid d)
    (hit : peer i = some a) : ∀ w ∈ eviction i a, Permitted l i w := by
  have cell (j : Nat) (small : j < NodeFind.slotCount) (off size : Nat)
      (fit : off+size ≤ 448) (positive : 0 < size) :
      Cell l (peerBase i j+BitVec.ofNat 64 off) size := by
    rw [← field_base base j off size]
    exact field_inside v small fit positive
  intro w hw
  unfold eviction stores at hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact .byte (cell a (peer_bound hit).1 104 1 (by decide) (by decide))
  cases pick : promoted (fun k => (i.peers k).routing) a with
  | none => simp [pick] at later
  | some j =>
    have small : j < NodeFind.slotCount := by
      simp only [promoted] at pick
      split at pick
      · exact scan_index pick
      · contradiction
    rw [pick] at later
    simp only [Option.map_some,Option.getD_some,promoteStores,List.mem_cons,List.not_mem_nil,or_false] at later
    rcases later with rfl | rfl | rfl | rfl
    · exact .byte (cell j small 104 1 (by decide) (by decide))
    · exact .byte (cell j small 106 1 (by decide) (by decide))
    · exact .byte (cell j small 107 1 (by decide) (by decide))
    · exact .word small (cell j small 128 8 (by decide) (by decide))

structure Applied (l : Layout) (code : Address → Prop) (m n : Memory) (xs : List Store) : Prop where
  written : Writes l m n xs
  saved : ∀ q, borrow l code q → n.read8 q = m.read8 q

theorem Applied.append {xs ys : List Store} (left : Applied l code m n xs) (right : Applied l code n t ys) :
    Applied l code m t (xs ++ ys) :=
  ⟨left.written.append right.written,fun q h => (right.saved q h).trans (left.saved q h)⟩

theorem Applied.octet {b : Byte} (g : Space l d (reserve l code)) (area : Cell l q 1)
    (w : RequestDispatch.Store l (reserve l code) m n q 1 (b.zeroExtend 64)) :
    Applied l code m n [.byte q b] := by
  have written := write_byte g w
  rw [show (b.zeroExtend 64).setWidth 8 = b by simp [BitVec.zeroExtend]] at written
  exact ⟨written,fun q hit => (w.edit area.1).text g area q (.inl (.inl hit))⟩

theorem Applied.word {v : Address} (g : Space l d (reserve l code)) (area : Cell l q 8)
    (w : RequestDispatch.Store l (reserve l code) m n q 8 v) :
    Applied l code m n [.word q v] :=
  ⟨write_word g w,fun q hit => (w.edit area.1).text g area q (.inl (.inl hit))⟩

end Discv5.RequestEnd
