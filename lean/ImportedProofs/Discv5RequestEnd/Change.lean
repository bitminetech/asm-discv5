import ImportedProofs.Discv5RequestEnd.Routing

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

open LookupStart (reserve)
variable {r : Fin 32} {a off width : Nat} {v : Address}

theorem slot_edit (g : Space l d code) (base : i.nodes = l.state+2096)
    (small : a < NodeFind.slotCount) (size : off+width ≤ 448) (positive : 0 < width)
    (write : RequestDispatch.Store l code m n (peerBase i a+BitVec.ofNat 64 off) width v) :
    Edit l code (field l a off width) m n := by
  rw [← field_base base a off width] at write
  exact write.edit (field_inside g.valid small size positive).1

theorem Routing.store (data : Routing l i m) (base : i.nodes = l.state+2096)
    (g : Space l d code) (small : a < NodeFind.slotCount)
    (size : off+width ≤ 448) (positive : 0 < width)
    (low : 107 ≤ off) (gap : off+width ≤ 120 ∨ 128 ≤ off)
    (write : RequestDispatch.Store l code m n (peerBase i a+BitVec.ofNat 64 off) width v) :
    Routing l i n :=
  data.update base g small size positive low gap (slot_edit g base small size positive write)

theorem Released.finish (h : Released l i book d code r m) (purpose : i.purpose = 2)
    (hit : peer i = some a)
    (write : RequestDispatch.Store l (reserve l code) m n (peerBase i a+108) 1 0) :
    Routing l i n ∧ n.read8 (peerBase i a+107) = (i.peers a).failures ∧
      Writes l m n [finished i a] := by
  have small := (peer_bound hit).1
  have base := h.layout.nodes
  have g := h.state.space
  have e := slot_edit (off := 108) g base small (by decide) (by decide) write
  have sep : (field l a 107 1).Disjoint (field l a 108 1) :=
    fields_apart g.valid small small (by decide) (by decide) (by decide) (by decide) (by decide)
  have kept := (e.field g (field_inside g.valid small (by decide) (by decide)) sep).octet 0
    (by change 0 < 1; decide)
  rw [BitVec.add_zero,field_base base] at kept
  exact ⟨(h.routing purpose).update base g small (by decide) (by decide) (by decide)
    (by decide) e,kept.trans (h.table purpose a small).failures,write_byte g write⟩

theorem Routing.fail (h : Routing l i m) (base : i.nodes = l.state+2096)
    (g : Space l d code) (hit : peer i = some a)
    (count : RequestDispatch.Store l code m n (peerBase i a+107) 1
      ((i.peers a).failures.zeroExtend 64 + 1))
    (stamp : RequestDispatch.Store l code n t (peerBase i a+128) 8 i.now) :
    Routing l i t ∧ Writes l m t (failed i a) := by
  have small := (peer_bound hit).1
  have next := h.store (off := 107) base g small (by decide) (by decide) (by decide) (by decide) count
  have byte := write_byte g count
  have narrow : ∀ w : Byte, (w.zeroExtend 64 + 1).setWidth 8 = w+1 := by decide +kernel
  rw [narrow] at byte
  exact ⟨next.store (off := 128) base g small (by decide) (by decide) (by decide) (by decide) stamp,
    byte.append (write_word g stamp)⟩

end Discv5.RequestEnd
