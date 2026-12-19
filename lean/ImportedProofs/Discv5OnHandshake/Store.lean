import ImportedProofs.Discv5OnHandshake.Settlement

namespace Discv5.OnHandshake

open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offsets_apart offset_within disjoint_flip workPrefix)
open SendMessage.Layout (atOffset session_inside)
open PacketEncode (SameBytes)
open OnMessagePacket (Intact ScanFrame OpenKeep)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 1200000

variable {l : Layout} {d : SendMessage.Input} {m n t : Memory} {i : Input}
  {j off : Nat} {src : Source} {code : Word}

open OnMessagePacket (Retained saves saves_inside saves_private marker marker_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

/-- Both local stores write an entire aligned word and preserve all other
    bytes of live caller storage, including the return frame. -/
structure Store (l : Layout) (m n : Memory) (addr value : Word) : Prop where
  valueAt : n.read64 addr = value
  rest : ∀ a, Retained l a → ¬(Region.mk addr 8).Contains a → n.read8 a = m.read8 a

def scratchHeader (l : Layout) := atOffset l.scratch 13536 8

theorem scratch_header (v : l.Valid d) :
    Within (scratchHeader l) (arena l) := by
  have sub := (record_areas v 0 (by decide)).scratch
  have fit := offset_within (off := 0) (n := 8) sub.1 (by change 0+8 ≤ 10240; decide) (by decide)
  simpa only [atOffset,BitVec.add_zero,arena,scratchHeader] using fit

theorem Store.initialize (v : l.Valid d) (step : Store l m n (arena l).base 10240) :
    n.read64 (arena l).base = 10240 ∧ BeforeOpen l m n ∧ SameBytes m n (saves l) := by
  have sub := scratch_header v
  have frame : RecordFrame l m n :=
    fun a keep away _ => step.rest a keep (fun hit => away (sub.2 _ hit))
  exact ⟨step.valueAt,frame.preserved v,frame.saved v⟩

def Consumed (l : Layout) (j : Nat) (m n : Memory) :=
  Store l m n (marker l j).base 0

theorem Consumed.frame (h : Consumed l j m n) (bound : j < 32) : ScanFrame l m n :=
  fun a data _ away => h.rest a (.inl data) (away j bound)

theorem Consumed.saved (h : Consumed l j m n) (v : l.Valid d) (bound : j < 32) :
    SameBytes m n (saves l) :=
  ⟨(saves_inside v).1,fun a x => h.rest a (.inr x)
    (fun y => saves_private v x (.inr (.inr ((marker_inside v bound).2 a y))))⟩

theorem Consumed.markers (h : Consumed l j m n) (v : l.Valid d) (bound : j < 32)
    (k : Nat) (hk : k < 32) :
    n.read64 (marker l k).base = if k = j then 0 else m.read64 (marker l k).base := by
  split
  · subst k; exact h.valueAt
  · rename_i ne
    have sep := OnMessagePacket.slots_disjoint v hk bound ne
    have inside {b : Nat} (hb : b < 32) : Within (marker l b) (OnMessagePacket.challengeSlot l b) :=
      offset_within (OnMessagePacket.challenge_slot v hb).1.1
        (by change 64+8 ≤ 136; decide) (by decide)
    have keep : SameBytes m n (marker l k) :=
      ⟨(marker_inside v hk).1,fun a x => h.rest a (.inl (.inr (.inr ((marker_inside v hk).2 a x))))
        (fun y => sep a ⟨(inside hk).2 _ x,(inside bound).2 _ y⟩)⟩
    exact keep.first (Nat.le_refl _)

end Discv5.OnHandshake
