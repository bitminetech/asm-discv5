import ImportedProofs.Discv5ENRDecode.X86ParseCall
import ImportedProofs.Discv5RLPDecode.X86Expected

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.Bucket.X86_64 (read_written_byte writeN_outside)

def tableRegion (s : Cpu) : Crypto.Baseline.Region := ⟨itemsPtr s, 9624⟩

/-- Byte ranges left intact from entry through the two pushes and table
    capacity store. The header occupies the first eight table bytes. -/
def PreservedAddress (s : Cpu) (p : Val) : Prop :=
  ¬(clearOutput s).Contains p ∧ ¬(clearLink s).Contains p ∧
    48 ≤ (p - savedBase s).toNat ∧ ∀ i < 8, p ≠ itemsPtr s + BitVec.ofNat 64 i

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu}
  {events : List Discv5.Zero.X86_64.Observation}

theorem Cleared.parse_keeps (run : Cleared base layout a s t events) (h : ClearRights base layout a s)
    (p : Val) (hold : PreservedAddress s p) :
    (parseCall base layout t).mem.read p = s.mem.read p := by
  obtain ⟨output, link, saved, table⟩ := hold
  rw [run.parse_memory, Mem.writeSize, Mem.writeSize, writeN_outside, writeN_outside]
  · exact run.initial h p output link saved
  · exact table
  · rintro i inside rfl
    exact link (Discv5.Bucket.X86_64.offset_in h.linkValid inside)

theorem Cleared.parse_sized (run : Cleared base layout a s t events) (h : ClearRights base layout a s)
    (valid : (tableRegion s).Valid) (align : (itemsPtr s).toNat % 8 = 0)
    (apart : ∀ i < 8, ¬(clearLink s).Contains (itemsPtr s + BitVec.ofNat 64 i)) :
    Rlp.Layout.Sized (parseCall base layout t).mem.read (tableRegion s) := by
  refine ⟨valid, align, by change 8 ≤ 9624; decide, by change 9624 < Rlp.Reference.wordLimit; decide, ?_⟩
  intro k
  change (parseCall base layout t).mem.read (itemsPtr s + BitVec.ofNat 64 (0 + k.val)) =
    BitVec.ofNat 8 (9624 / 256 ^ k.val)
  rw [Nat.zero_add, run.parse_memory, Mem.writeSize, Mem.writeSize, writeN_outside]
  · rw [read_written_byte _ _ _ Size.q.bytes _ k.isLt (by decide)]
    exact (show ∀ i : Fin 8, (9624#64 >>> (8 * i.val)).setWidth 8 =
      BitVec.ofNat 8 (9624 / 256 ^ i.val) by decide +kernel) k
  · intro i inside eq
    apply apart k k.isLt
    rw [eq]
    exact Discv5.Bucket.X86_64.offset_in h.linkValid inside

theorem word_kept {m n : Mem} {ptr : Val} {off v : Nat}
    (word : Rlp.Layout.WordAt m.read ptr off v)
    (same : ∀ j < 8, n.read (ptr + BitVec.ofNat 64 (off + j)) =
      m.read (ptr + BitVec.ofNat 64 (off + j))) : Rlp.Layout.WordAt n.read ptr off v :=
  ⟨word.1, fun i => (same _ i.isLt).trans (word.2 i)⟩

theorem bytes_kept {m n : Mem} {encoded : Crypto.Baseline.Region} {off : Nat} {wire : ByteArray}
    (input : Rlp.Layout.ByteListAt m.read encoded off wire)
    (same : ∀ i < encoded.bytes, n.read (encoded.base + BitVec.ofNat 64 i) =
      m.read (encoded.base + BitVec.ofNat 64 i)) : Rlp.Layout.ByteListAt n.read encoded off wire := by
  obtain ⟨⟨⟨valid, align, room, size⟩, lower, aligned, fit, offset, count⟩, payload⟩ := input
  refine ⟨⟨⟨valid, align, room, word_kept size ?_⟩, lower, aligned, fit,
    word_kept offset ?_, word_kept count ?_⟩, ?_⟩
  · intro j inside; exact same _ (by omega)
  · intro j inside; exact same _ (by omega)
  · intro j inside; exact same _ (by omega)
  · intro i
    exact (same _ (by have := i.isLt; omega)).trans (payload i)

end Discv5.ENRDecode.X86_64
