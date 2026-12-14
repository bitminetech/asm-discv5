import ImportedProofs.Discv5ENRDecode.X86ByteBranch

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

open Discv5.Bucket.X86_64 (offset_in)

def nameImage := [keyTable.toArray]

structure NameMapping (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu) : Prop where
  image : loaded nameImage (namePtr base) s
  code : Crypto.X86_64.Linked.CodeAuthority nameImage (namePtr base) a
  read : ∀ j n, j + n ≤ keyTable.length →
    DataPermitted a ⟨false, namePtr base + BitVec.ofNat 64 j, n⟩
  initial : ∀ i < keyTable.length, PreservedAddress s (namePtr base + BitVec.ofNat 64 i)
  separated : ∀ i < keyTable.length, OutsideParse base layout s (namePtr base + BitVec.ofNat 64 i)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

theorem Parsed.names (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (names : NameMapping base layout a s) : loaded nameImage (namePtr base) u := by
  intro i inside
  obtain ⟨out, link, save, _⟩ := names.initial i inside
  have same := (p.keeps run h _ (names.separated i inside)).trans
    (run.initial h.toClearRights _ out link save)
  exact (congrArg UInt8.ofBitVec same).trans (names.image i inside)

theorem name_byte (img : loaded nameImage (namePtr base) t) (i : Nat) (bound : i < keyTable.length) :
    t.mem.read (namePtr base + BitVec.ofNat 64 i) = keyTable[i].toBitVec := by
  have value := img i bound
  change UInt8.ofBitVec (t.mem.read (namePtr base + BitVec.ofNat 64 i)) = keyTable[i]! at value
  rw [getElem!_pos keyTable i bound] at value
  exact congrArg UInt8.toBitVec value

def nameBits (j : Nat) : Nat → Val
  | 0 => 0
  | n+1 => (nameBits (j+1) n <<< 8) ||| keyTable[j]!.toBitVec.setWidth 64

def nameWord (j : Nat) (sz : Size) := nameBits j sz.bytes

theorem name_read (img : loaded nameImage (namePtr base) t)
    (j : Nat) (sz : Size) (bound : j + sz.bytes ≤ keyTable.length) :
    t.mem.readSize sz (namePtr base + BitVec.ofNat 64 j) = nameWord j sz := by
  unfold nameWord Mem.readSize
  generalize sz.bytes = n at *
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have next : namePtr base + BitVec.ofNat 64 j + 1 = namePtr base + BitVec.ofNat 64 (j+1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl
    rw [Mem.readN, nameBits, next, ih _ (by omega), name_byte img j (by omega),
      getElem!_pos keyTable j (by omega)]

end Discv5.ENRDecode.X86_64
