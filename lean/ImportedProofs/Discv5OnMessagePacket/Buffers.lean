import ImportedProofs.Discv5OnMessagePacket.Table

namespace Discv5.OnMessagePacket
open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (EncodedByteList)
open SendMessage (Layout Within offset_aligned offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open PacketEncode.Layout (WellLocated)

def inbound (l : Layout) := atOffset l.scratch 8080 1304
def decodedHeader (l : Layout) := atOffset l.scratch 136 1064
def keyArea (l : Layout) (k : Nat) := atOffset l.stateArea (200112 + 112*k + 88) 16
def usedArea (l : Layout) (k : Nat) := atOffset l.stateArea (200112 + 112*k + 64) 8
def packetList (i : Input) (offset : Nat) : Crypto.Reference.ByteList := ⟨1304,offset,i.packet⟩

structure DecryptRegions (l : Layout) (k : Nat) : Prop where
  head : Within (decodedHeader l) l.scratch
  source : Within (inbound l) l.scratch
  key : Within (keyArea l k) l.stateArea
  destination : Within l.plaintext l.scratch
  marker : Within (usedArea l k) l.stateArea
  headAlign : WellLocated (decodedHeader l)
  sourceAlign : WellLocated (inbound l)
  keyAlign : WellLocated (keyArea l k)
  destAlign : WellLocated l.plaintext
  markerAlign : WellLocated (usedArea l k)
  headDest : l.plaintext.Disjoint (decodedHeader l)
  keyDest : l.plaintext.Disjoint (keyArea l k)
  sourceDest : l.plaintext.Disjoint (inbound l)

variable {i : Input} {d : SendMessage.Input} {k : Nat} {l : Layout}

theorem decrypt_regions (v : l.Valid d) (hit : session i = some k) :
    DecryptRegions l k := by
  have bound := session_bound hit
  have room := v.room
  have id : Within (keyArea l k) l.stateArea :=
    offset_within v.state.1 (by change 200112 + 112*k + 88 + 16 ≤ 245392; omega) (by decide)
  have dest : Within l.plaintext l.scratch :=
    offset_within v.scratch.1 (by omega) (by decide)
  exact ⟨offset_within v.scratch.1 (by omega) (by decide),
    offset_within v.scratch.1 (by omega) (by decide),id,dest,
    offset_within v.state.1 (by change 200112 + 112*k + 64 + 8 ≤ 245392; omega) (by decide),
    offset_aligned v.scratch (by omega) (by decide) (by decide),
    offset_aligned v.scratch (by omega) (by decide) (by decide),
    offset_aligned v.state (by change 200112 + 112*k + 88 + 16 ≤ 245392; omega) (by decide) (by omega),
    offset_aligned v.scratch (by omega) (by decide) (by decide),
    offset_aligned v.state (by change 200112 + 112*k + 64 + 8 ≤ 245392; omega) (by decide) (by omega),
    disjoint_flip (offsets_apart v.scratch.1 (by decide) (by omega) (by decide) (by decide)),
    disjoint_flip (id.left (dest.right v.stateScratch)),
    offsets_apart v.scratch.1 (by decide) (by omega) (by decide) (by decide)⟩

/-- Input encoding and independently sized writable message buffer. The
    message bytes beyond the capacity field are unconstrained. -/
structure Encrypted (l : Layout) (i : Input) (offset : Nat) (m : Arm64.Memory) : Prop where
  layout : (packetList i offset).WellFormed
  packet : EncodedByteList m (inbound l).base (packetList i offset)
  aad : EncodedByteList m ((decodedHeader l).base + 528) (MessageDecrypt.associatedList i.header)
  nonce : ∀ j : Fin 12, m.read8 ((decodedHeader l).base + 16 + BitVec.ofNat 64 j.val) =
    i.header.nonce[j].toBitVec
  key : ∀ k < 256, ∀ j : Fin 16, m.read8 ((keyArea l k).base + BitVec.ofNat 64 j.val) =
    (i.readKey k)[j].toBitVec
  capacity : m.read64 l.plaintext.base = 1304

theorem no_overlap (v : l.Valid d) (buf : DecryptRegions l k) {stack : Region}
    (reserved : ∀ q, stack.Contains q → l.stack.Contains q)
    {p : Address} (write : stack.Contains p ∨ l.plaintext.Contains p) :
    ¬ ((decodedHeader l).Contains p ∨ (keyArea l k).Contains p ∨ (inbound l).Contains p) := by
  rintro (h | h | h) <;> rcases write with st | dst
  · exact v.stackScratch p ⟨reserved _ st,buf.head.2 _ h⟩
  · exact buf.headDest p ⟨dst,h⟩
  · exact v.stackState p ⟨reserved _ st,buf.key.2 _ h⟩
  · exact buf.keyDest p ⟨dst,h⟩
  · exact v.stackScratch p ⟨reserved _ st,buf.source.2 _ h⟩
  · exact buf.sourceDest p ⟨dst,h⟩

end Discv5.OnMessagePacket
