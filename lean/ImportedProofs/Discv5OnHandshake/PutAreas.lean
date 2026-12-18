import ImportedProofs.Discv5OnHandshake.Cache
import ImportedProofs.Discv5SendMessage.FindScope

namespace Discv5.OnHandshake
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (Layout Within offset_within offset_aligned)
open SendMessage.Layout (atOffset)
open OnMessagePacket (childArea local_slice callSP)

variable {l : Layout} {d : SendMessage.Input} {i : Input}
  {a b : Word} {n j h : Nat}

structure PutAreas (l : Layout) : Prop where
  room : l.scratch.base.toNat + 32 ≤ 2^64
  context : Within (atOffset l.scratch 8 8) l.scratch
  clock : Within (atOffset l.scratch 24 8) l.scratch
  id : Within (atOffset l.scratch 176 32) l.scratch
  endpoint : Within (atOffset l.scratch 32 32) l.scratch
  write : Within (atOffset l.scratch 13080 16) l.scratch
  read : Within (atOffset l.scratch 13064 16) l.scratch
  writeAligned : (l.scratch.base+13080#64).toNat % 8 = 0
  readAligned : (l.scratch.base+13064#64).toNat % 8 = 0
  table : Within l.sessionArea l.stateArea
  tableAligned : l.sessionArea.base.toNat % 8 = 0
  tableBound : l.state.toNat + SessionFind.sessionsOffset +
    SessionFind.slotCount * SessionFind.slotSize ≤ 2^64

theorem put_areas (v : l.Valid d) : PutAreas l := by
  have room := v.room
  have fit : l.scratch.base.toNat + l.scratch.bytes ≤ 2^64 := v.scratch.1
  obtain ⟨_,table,ctx,aligned,_⟩ := SendMessage.lookup_areas v
  refine ⟨by omega,ctx,?_,?_,?_,?_,?_,?_,?_,Layout.session_inside v,aligned,table⟩
  · exact offset_within v.scratch.1 (by omega) (by decide)
  · exact offset_within v.scratch.1 (by omega) (by decide)
  · exact offset_within v.scratch.1 (by omega) (by decide)
  · exact offset_within v.scratch.1 (by omega) (by decide)
  · exact offset_within v.scratch.1 (by omega) (by decide)
  · exact (offset_aligned (off := 13080) (n := 16) v.scratch (by omega) (by decide) (by decide)).2
  · exact (offset_aligned (off := 13064) (n := 16) v.scratch (by omega) (by decide) (by decide)).2

theorem put_inside {r u : Region} (w : Within r u) (j : Nat) (fit : j < r.bytes) :
    u.Contains (r.base + BitVec.ofNat 64 j) :=
  w.2 _ (caller_region_contains_offset _ w.1 j fit)

theorem put_inside_add {r u : Region} (w : Within r u) (h j : Nat) (fit : h + j < r.bytes) :
    u.Contains (r.base + BitVec.ofNat 64 h + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact put_inside w _ fit

theorem put_slot_part (v : l.Valid d) (i : Input) (h n : Nat) (fit : h + n ≤ 112)
    (pos : 0 < n) : Within (atOffset (chosenSlot l i) h n) l.stateArea :=
  (offset_within (chosen_inside v i).1 fit pos).trans (chosen_inside v i)

theorem put_stack (v : l.Valid d) {sp : Word} (ptr : sp = callSP l) (depth : Nat)
    (fit : depth ≤ 3968) : Within (childArea sp depth) l.stack :=
  (local_slice v fit ptr).2

end Discv5.OnHandshake
