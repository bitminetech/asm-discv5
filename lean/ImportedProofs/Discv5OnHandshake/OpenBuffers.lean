import ImportedProofs.Discv5OnHandshake.KeyResult
import ImportedProofs.Discv5OnHandshake.Wire
import ImportedProofs.Discv5OnMessagePacket.Handoff

namespace Discv5.OnHandshake
open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (EncodedByteList)
open SendMessage (Layout Within offset_aligned offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open PacketEncode.Layout (WellLocated)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open AES128GHASH.RV64 (octets)

abbrev inbound := OnMessagePacket.inbound
abbrev decodedHeader := OnMessagePacket.decodedHeader
def keyArea (l : Layout) := atOffset l.scratch 13064 16
def packetList (i : Input) (offset : Nat) : Crypto.Reference.ByteList := ⟨1304,offset,i.packet⟩

structure DecryptRegions (l : Layout) : Prop where
  head : Within (decodedHeader l) l.scratch
  source : Within (inbound l) l.scratch
  key : Within (keyArea l) l.scratch
  destination : Within l.plaintext l.scratch
  headAlign : WellLocated (decodedHeader l)
  sourceAlign : WellLocated (inbound l)
  keyAlign : WellLocated (keyArea l)
  destAlign : WellLocated l.plaintext
  headDest : l.plaintext.Disjoint (decodedHeader l)
  keyDest : l.plaintext.Disjoint (keyArea l)
  sourceDest : l.plaintext.Disjoint (inbound l)

variable {i : Input} {d : SendMessage.Input} {k : SessionKeys} {l : Layout}

theorem decrypt_regions (v : l.Valid d) : DecryptRegions l := by
  have room := v.room
  exact ⟨offset_within v.scratch.1 (by omega) (by decide),
    offset_within v.scratch.1 (by omega) (by decide),
    offset_within v.scratch.1 (by omega) (by decide),
    offset_within v.scratch.1 (by omega) (by decide),
    offset_aligned v.scratch (by omega) (by decide) (by decide),
    offset_aligned v.scratch (by omega) (by decide) (by decide),
    offset_aligned v.scratch (by omega) (by decide) (by decide),
    offset_aligned v.scratch (by omega) (by decide) (by decide),
    disjoint_flip (offsets_apart v.scratch.1 (by decide) (by omega) (by decide) (by decide)),
    offsets_apart v.scratch.1 (by decide) (by omega) (by decide) (by decide),
    offsets_apart v.scratch.1 (by decide) (by omega) (by decide) (by decide)⟩

theorem no_overlap (v : l.Valid d) (buf : DecryptRegions l) {stack : Region}
    (reserved : ∀ q, stack.Contains q → l.stack.Contains q)
    {p : Address} (write : stack.Contains p ∨ l.plaintext.Contains p) :
    ¬ ((decodedHeader l).Contains p ∨ (keyArea l).Contains p ∨ (inbound l).Contains p) := by
  rintro (h | h | h) <;> rcases write with st | dst
  · exact v.stackScratch p ⟨reserved _ st,buf.head.2 _ h⟩
  · exact buf.headDest p ⟨dst,h⟩
  · exact v.stackScratch p ⟨reserved _ st,buf.key.2 _ h⟩
  · exact buf.keyDest p ⟨dst,h⟩
  · exact v.stackScratch p ⟨reserved _ st,buf.source.2 _ h⟩
  · exact buf.sourceDest p ⟨dst,h⟩

theorem stack_output (v : l.Valid d) (buf : DecryptRegions l)
    {stack : Region} (reserved : Within stack l.stack) :
    stack.Disjoint l.plaintext :=
  reserved.left (buf.destination.right v.stackScratch)

structure CipherInput (l : Layout) (i : Input) (offset : Nat) (m : Arm64.Memory) : Prop where
  layout : (packetList i offset).WellFormed
  packet : EncodedByteList m (inbound l).base (packetList i offset)
  aad : EncodedByteList m ((decodedHeader l).base + 528) (MessageDecrypt.associatedList i.header)
  nonce : ∀ j : Fin 12, m.read8 ((decodedHeader l).base + 16 + BitVec.ofNat 64 j.val) =
    i.header.nonce[j].toBitVec
  capacity : m.read64 l.plaintext.base = 1304

structure Encrypted (l : Layout) (i : Input) (offset : Nat) (k : SessionKeys) (m : Arm64.Memory) : Prop
    extends CipherInput l i offset m where
  key : ∀ j : Fin 16, m.read8 ((keyArea l).base + BitVec.ofNat 64 j.val) =
    (readKey k)[j].toBitVec

variable {m n : Arm64.Memory} {slot off : Nat} {code : Word}

theorem key_octet (result : KeyResult l i slot m n code)
    (success : DeriveKeys.reference (derivation i slot) = some k)
    (j : Nat) (h : j < 32) :
    n.read8 ((materialArea l).base + BitVec.ofNat 64 j) =
      (DeriveKeys.encode k)[j]!.toBitVec := by
  have ok := result.success k success
  have size : (DeriveKeys.encode k).size = 32 := by
    obtain ⟨a,b⟩ := lengths success
    simp [DeriveKeys.encode,a,b]
  have idx : j < (DeriveKeys.encode k).size := by omega
  have eq := congrArg (fun xs => xs[j]!) ok
  have fit : j < (octets n (materialArea l).base 32).length := by simpa [octets] using h
  have fit' : j < (DeriveKeys.encode k).data.toList.length := by
    rw [Array.length_toList]; exact idx
  simp only [getElem!_pos (octets n (materialArea l).base 32) j fit,
    getElem!_pos (DeriveKeys.encode k).data.toList j fit',Array.getElem_toList] at eq
  rw [getElem!_pos (DeriveKeys.encode k) j idx]
  simp only [octets,List.getElem_map,List.getElem_range] at eq
  exact congrArg UInt8.toBitVec eq

theorem encrypted (result : KeyResult l i slot m n code)
    (success : DeriveKeys.reference (derivation i slot) = some k)
    {t : Arm64.Memory} (intact : OnMessagePacket.Intact l n t)
    (valid : l.Valid d) (cipher : CipherInput l i off t) : Encrypted l i off k t := by
  refine ⟨cipher,fun j => ?_⟩
  have sub := (decrypt_regions valid).key
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ sub.1 j.val j.isLt
  rw [intact _ (.inl (sub.2 _ hit))]
  exact (key_octet result success j.val (by omega)).trans
    ((directions success j.val j.isLt).1.symm.trans (directions success j.val j.isLt).2.2)

end Discv5.OnHandshake
