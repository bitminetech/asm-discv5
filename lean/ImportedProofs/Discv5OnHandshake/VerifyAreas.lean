import ImportedProofs.Discv5OnHandshake.Nodes
import ImportedProofs.Discv5OnHandshake.RecordFrame

namespace Discv5.OnHandshake
open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offset_within offset_aligned offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (PacketData challengeSlot)
open PacketEncode.Layout (WellLocated)
open AES128GHASH.RV64 (octets)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {j n : Nat} {src : Source} {m : Memory}

def staticKey (l : Layout) : Source → Word
  | .cached k => member l k + 32
  | .supplied _ => l.scratch.base + 2296

def staticRegion (l : Layout) (src : Source) : Region := ⟨staticKey l src,33⟩
def verdict (l : Layout) := atOffset l.scratch 11016 8

def Source.Bounded : Source → Prop
  | .cached k => k < 442
  | .supplied _ => True

theorem cached_bound (h : resolve i = some src) : src.Bounded := by
  unfold resolve at h
  split at h
  · cases eq : lookup i with
    | none => simp [eq] at h
    | some k =>
      simp only [eq,Option.map_some,Option.some.injEq] at h
      subst src
      exact table_bound eq
  · split at h
    · split at h
      · split at h
        · cases h; trivial
        · contradiction
      · contradiction
    · contradiction

theorem cached_location (l : Layout) (n : Nat) :
    staticRegion l (.cached n) = atOffset l.stateArea (2096+448*n+32) 33 := by
  simp only [staticRegion,staticKey,member,nodeTable,atOffset,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

structure VerifyAreas (l : Layout) (j : Nat) (src : Source) : Prop where
  key : HeldBytes l (staticRegion l src)
  keyAligned : (staticKey l src).toNat % 8 = 0
  challenge : Within (keyBuffers l j).salt l.stateArea
  challengeAligned : (keyBuffers l j).challenge.toNat % 8 = 0
  header : Within (decodedHeader l) l.scratch
  headerAligned : (decodedHeader l).base.toNat % 8 = 0
  destination : Within l.sourceId l.stateArea
  destinationAligned : l.sourceId.base.toNat % 8 = 0
  result : Within (verdict l) l.scratch
  resultAligned : (verdict l).base.toNat % 8 = 0
  resultKey : (verdict l).Disjoint (staticRegion l src)
  resultHeader : (verdict l).Disjoint (decodedHeader l)

theorem verify_areas (v : l.Valid d) (bound : j < 32) (peer : src.Bounded) :
    VerifyAreas l j src := by
  have room := v.room
  have data := key_loan v bound
  have head := decrypt_regions v
  have dst : Within l.sourceId l.stateArea :=
    offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)
  have result : Within (verdict l) l.scratch :=
    offset_within (off := 11016) (n := 8) v.scratch.1 (by omega) (by decide)
  have key : HeldBytes l (staticRegion l src) ∧ (staticRegion l src).base.toNat % 8 = 0 ∧
      (verdict l).Disjoint (staticRegion l src) := by
    cases src with
    | cached k =>
      rw [cached_location]
      change k < 442 at peer
      have fit : 2096+448*k+32+33 ≤ l.stateArea.bytes := by change _ ≤ 245392; omega
      have sub := offset_within v.state.1 fit (by decide)
      exact ⟨⟨sub.1,fun _ hit => .inr (.inr (sub.2 _ hit))⟩,
        (offset_aligned v.state fit (by decide) (by omega)).2,
        disjoint_flip (sub.left (result.right v.stateScratch))⟩
    | supplied r =>
      have sub : Within (atOffset l.scratch 2296 33) l.scratch :=
        offset_within v.scratch.1 (by omega) (by decide)
      exact ⟨⟨sub.1,fun _ hit => .inl (sub.2 _ hit)⟩,
        (offset_aligned (off := 2296) (n := 33) v.scratch (by omega) (by decide) (by decide)).2,
        disjoint_flip (offsets_apart (off := 2296) (n := 33) (other := 11016) (size := 8)
          v.scratch.1 (by decide) (by omega) (by decide) (by decide))⟩
  exact ⟨key.1,key.2.1,data.salt,data.alignment.2.2.1,head.head,head.headAlign.2,dst,
    (offset_aligned (off := 72) (n := 32) v.state (by change _ ≤ 245392; decide) (by decide) (by decide)).2,
    result,(offset_aligned (off := 11016) (n := 8) v.scratch (by omega) (by decide) (by decide)).2,
    key.2.2,disjoint_flip (offsets_apart (off := 136) (n := 1064) (other := 11016) (size := 8)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide))⟩

end Discv5.OnHandshake
