import ImportedProofs.Discv5RequestEnd.Change
import ImportedProofs.Discv5LookupStart.Under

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

variable {r : Fin 32}

theorem LayoutAt.id_area (h : LayoutAt l i d r) (v : l.Valid d) :
    Within (⟨i.request,32⟩ : Region) l.stateArea := by
  have area := record_inside v r.isLt
  have part := offset_within (off := 0) (n := 32) area.1
    (by change 0+32 ≤ 152; decide) (by decide)
  rw [h.req]
  simpa only [atOffset,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using part.trans area

theorem LayoutAt.nodes_area (h : LayoutAt l i d r) (v : l.Valid d) :
    Within (⟨i.nodes,NodeFind.slotCount*NodeFind.slotSize⟩ : Region) l.stateArea := by
  rw [h.nodes]
  exact offset_within (off := 2096) (n := 442*448) v.state.1
    (by change 2096+442*448 ≤ 245392; decide) (by decide)

theorem nodes_valid (v : l.Valid d) :
    l.state.toNat+NodeFind.nodesOffset+NodeFind.slotCount*NodeFind.slotSize ≤ 2^64 ∧
      l.state+2096 ≠ 0 := by
  have valid : l.state.toNat+245392 ≤ 2^64 := v.state.1
  refine ⟨?_,?_⟩
  · change l.state.toNat+2096+442*448 ≤ 2^64
    omega
  · intro eq
    have h := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,show (2096 : Address).toNat = 2096 by rfl,Nat.mod_eq_of_lt (by omega)] at h
    change _ = 0 at h
    omega

theorem context_valid (v : l.Valid d) : l.scratch.base.toNat + 16 ≤ 2^64 := by
  have valid : l.scratch.base.toNat+l.scratch.bytes ≤ 2^64 := v.scratch.1
  have size := v.room
  omega

end Discv5.RequestEnd
