import ImportedProofs.Discv5OnHandshake.Challenge
import ImportedProofs.Discv5OnHandshake.Cache
import ImportedProofs.Discv5OnMessagePacket.ScanFrame

namespace Discv5.OnHandshake
open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offsets_apart offset_within)
open SendMessage.Layout (atOffset)
open OnMessagePacket (ScanFrame challengeTable marker challengeSlot challenge_table challenge_slot)
open PacketEncode (SameBytes)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n : Memory} {j : Nat}

/-- Expiration writes touch timestamps only, past the node and session tables. -/
def beforeChallenges (l : Layout) : Region := ⟨l.state,228784⟩

def front (l : Layout) : Region := ⟨l.scratch.base,336⟩

theorem front_inside (v : l.Valid d) : Within (front l) l.scratch := by
  have room := v.room
  have w := offset_within (off := 0) (n := 336) v.scratch.1 (by omega) (by decide)
  simpa only [atOffset,BitVec.add_zero] using w

theorem before_inside (v : l.Valid d) : Within (beforeChallenges l) l.stateArea := by
  have w := offset_within (off := 0) (n := 228784) v.state.1
    (by change 0+228784 ≤ 245392; decide) (by decide)
  simpa only [atOffset,Layout.stateArea,BitVec.add_zero] using w

theorem marker_in_table (v : l.Valid d) (hj : j < 32) :
    Within (marker l j) (challengeTable l) := by
  have size : (challengeTable l).bytes = 32 * 136 := rfl
  have slot : Within (challengeSlot l j) (challengeTable l) :=
    offset_within (off := j*136) (n := 136) (challenge_table v).1.1 (by omega) (by decide)
  exact (offset_within (off := 64) (n := 8) slot.1 (by change 64+8 ≤ 136; decide)
    (by decide)).trans slot

theorem tables_unchanged (v : l.Valid d) (run : ScanFrame l m n) :
    SameBytes m n (beforeChallenges l) := by
  have sub := before_inside v
  have apart : (beforeChallenges l).Disjoint (challengeTable l) := by
    have sep := offsets_apart (off := 0) (n := 228784) (other := 228784) (size := 32*136)
      v.state.1 (by decide) (by change 228784+32*136 ≤ 245392; decide) (by decide) (by decide)
    simpa only [atOffset,Layout.stateArea,BitVec.add_zero] using sep
  refine ⟨sub.1,?_⟩
  intro a h
  have state := sub.2 a h
  exact run a (.inr (.inr state)) (fun bad => v.stackState _ ⟨bad,state⟩)
    (fun k hk bad => apart _ ⟨h,(marker_in_table v hk).2 _ bad⟩)

theorem ingredients_preserved (v : l.Valid d) (run : ScanFrame l m n)
    (bound : j < 32) (data : Ingredients l i j m) : Ingredients l i j n := by
  have room := v.room
  have key := (tables_unchanged v run).slice (off := 0) (len := 32)
    (by change 0+32 ≤ 228784; decide)
  have peer := (run.scratch v).slice (off := 296) (len := 33) (by omega)
  have salt := run.slot v bound (off := 72) (len := 63) (by decide) (by decide) (.inr (by decide))
  simp only [beforeChallenges,BitVec.add_zero] at key
  exact ⟨(kept_octets key.1 key.2).trans data.scalar,(kept_octets peer.1 peer.2).trans data.peer,
    (kept_octets salt.1 salt.2).trans data.challenge⟩

theorem Cache.advance (cache : Cache l i m) (head : SameBytes m n (front l))
    (slots : SameBytes m n l.sessionArea) : Cache l i n := by
  have size : (front l).bytes = 336 := rfl
  refine ⟨(head.word 8 (by omega)).trans cache.state,(head.word 24 (by omega)).trans cache.now,
    fun k hk => ((head.slice (off := 176) (len := 32) (by omega)).octet k hk).trans (cache.sender k hk),
    fun k hk => ((head.slice (off := 32) (len := 32) (by omega)).octet k hk).trans (cache.endpoint k hk),?_⟩
  intro k hk
  have stable := slots.slice (off := 112*k) (len := 112) (by change 112*k+112 ≤ 112*256; omega)
  have eq : l.sessionArea.base + BitVec.ofNat 64 (112*k) = (l.slot k).base := by
    simp only [Layout.slot,Layout.sessionArea,atOffset,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [eq] at stable
  have prev := cache.slots k hk
  refine ⟨(stable.word 64 (by change 64+8 ≤ 112; decide)).trans prev.marker,?_,?_⟩
  · exact fun b hb => (stable.octet b (by change b < 112; omega)).trans (prev.id b hb)
  · exact fun b hb => ((stable.slice (off := 32) (len := 32) (by change 32+32 ≤ 112; decide)).octet b hb).trans
      (prev.endpoint b hb)

theorem Cache.after_probe (cache : Cache l i m) (v : l.Valid d) (run : ScanFrame l m n) :
    Cache l i n :=
  cache.advance ((run.scratch v).inside (front_inside v))
    ((tables_unchanged v run).slice (off := 200112) (len := 112*256)
      (by change 200112+112*256 ≤ 228784; decide))

end Discv5.OnHandshake
