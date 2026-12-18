import ImportedProofs.Discv5OnMessagePacket.Challenge
import ImportedProofs.Discv5OnMessagePacket.ChildStack

namespace Discv5.OnMessagePacket

open Crypto.Baseline (Address Region)
open SendMessage (Layout Within offset_aligned offset_within)
open SendMessage.Layout (atOffset)

variable {l : Layout} {d : SendMessage.Input}

def marker (l : Layout) (k : Nat) := atOffset (challengeSlot l k) 64 8

theorem marker_inside (v : l.Valid d) {k : Nat} (bound : k < 32) :
    Within (marker l k) l.stateArea := by
  have inside := (challenge_slot v bound).1
  exact (offset_within inside.1 (off := 64) (n := 8)
    (by change 64+8 ≤ 136; decide) (by decide)).trans inside

theorem marker_bytes {k : Nat}
    {q : Address} (h : (marker l k).Contains q) :
    q = (challengeSlot l k).base + 64 + BitVec.ofNat 64 (q.toNat - (marker l k).base.toNat) ∧
      q.toNat - (marker l k).base.toNat < 8 := by
  change (marker l k).base.toNat ≤ q.toNat ∧ q.toNat < (marker l k).base.toNat + 8 at h
  refine ⟨?_,by omega⟩
  change q = (marker l k).base + _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q.toNat - (marker l k).base.toNat < 2^64 by omega),Nat.add_sub_of_le h.1,
    Nat.mod_eq_of_lt q.isLt]

theorem challenge_areas (v : l.Valid d) :
    l.scratch.base.toNat + 32 ≤ 2^64 ∧
    l.state.toNat + 228784 + 32 * 136 ≤ 2^64 ∧
    (challengeTable l).base ≠ 0 ∧
    (challengeTable l).base.toNat % 8 = 0 ∧
    Within (atOffset l.scratch 8 8) l.scratch ∧
    Within (atOffset l.scratch 24 8) l.scratch ∧
    Within (atOffset l.scratch 176 32) l.scratch ∧
    Within (atOffset l.scratch 32 32) l.scratch ∧
    (l.scratch.base + 8).toNat % 8 = 0 ∧ (l.scratch.base + 24).toNat % 8 = 0 := by
  have sv : l.scratch.base.toNat + l.scratch.bytes ≤ 2^64 := v.scratch.1
  have tv : l.state.toNat + 245392 ≤ 2^64 := v.state.1
  have room := v.room
  refine ⟨by omega,by omega,?_,(challenge_table v).2.2,
    offset_within v.scratch.1 (by omega) (by decide),
    offset_within v.scratch.1 (by omega) (by decide),
    offset_within v.scratch.1 (by omega) (by decide),
    offset_within v.scratch.1 (by omega) (by decide),?_,?_⟩
  · have nz := (challenge_slot v (j := 0) (by decide)).2.2
    simpa only [challengeSlot,Nat.zero_mul,BitVec.add_zero] using nz
  · exact (offset_aligned (off := 8) (n := 8) v.scratch (by omega) (by decide) (by decide)).2
  · exact (offset_aligned (off := 24) (n := 8) v.scratch (by omega) (by decide) (by decide)).2

end Discv5.OnMessagePacket
