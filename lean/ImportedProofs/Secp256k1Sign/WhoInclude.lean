import ImportedProofs.Secp256k1Sign.WhoDescriptor

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset seed_regions cursor_inside slot_inside session_inside cursor_sessions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2000000
set_option maxRecDepth 34000

variable {i : Input} {j : Nat} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

def markedRecord (i : Input) (m : Memory) :=
  m.write64 (i.layout.header.base + 216) (m.read64 (i.layout.state + 184))

def recordLength (i : Input) := i.mem.read64 (i.layout.state + 184)

theorem record_target_byte (v : i.layout.Valid i.send) (valid : i.Valid) (b : Nat) (hb : b < recordSize i) :
    (recordTarget i).Contains ((recordTarget i).base + BitVec.ofNat 64 b) ∧
    i.layout.scratch.Contains ((recordTarget i).base + BitVec.ofNat 64 b) := by
  have room := v.room
  have count := valid.record
  rw [target_offset]
  have area := offset_within (off := 1424) (n := recordSize i) v.scratch.1 (by omega) (by omega)
  have hit := caller_region_contains_offset _ area.1 b hb
  exact ⟨hit,area.2 _ hit⟩

theorem Comparing.include_record {pre post : Memory} {physical : Address → Address}
    (h : Comparing i pt k sig m) (v : i.layout.Valid i.send)
    (valid : i.Valid) (yes : older i = true)
    (copy : Copied physical pre.read8 post.read8 (recordTarget i).base (i.layout.state + 192) (recordSize i))
    (unique : ∀ a, held i a → ∀ b, i.layout.scratch.Contains b → physical a = physical b → a = b)
    (before : ∀ p, held i p → pre.read8 p = (markedRecord i m).read8 p)
    (after : ∀ p, held i p → n.read8 p = post.read8 p) : ForMessage i pt k sig n := by
  have count := valid.record
  have src := offset_within (off := 192) (n := 300) v.state.1 (by change 192+300 ≤ 245392; decide)
    (by decide)
  apply h.attach v valid yes
  constructor
  · intro b hb
    change b < recordSize i at hb
    exact (after _ (.inr (record_target_byte v valid b hb).2)).trans
      ((copy.bytes b hb).trans (before _ (.inl (src.2 _ (caller_region_contains_offset _ src.1 b
        (Nat.lt_of_lt_of_le hb count))))))
  · intro p hit away
    refine (after p hit).trans ((copy.frame p ?_).trans (before p hit))
    intro b hb eq
    have dst := record_target_byte v valid b hb
    exact away ((unique p hit _ dst.2 eq).symm ▸ dst.1)

theorem SearchPublic.record {other : Input} (pub : SearchPublic i other)
    (count : recordSize i = recordSize other) :
    (recordTarget i).base = (recordTarget other).base ∧ recordLength i = recordLength other := by
  rw [target_offset,target_offset]
  unfold atOffset
  rw [pub.context]
  exact ⟨rfl,BitVec.eq_of_toNat_eq count⟩

end Discv5.OnWhoareyou
