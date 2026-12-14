import ImportedProofs.Discv5ENRDecode.X86Initialize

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

open Discv5.Bucket.X86_64 (writeN_outside offset_in read_write_word)

def outputBase (s : Cpu) := s.regs.get .rdx

structure OutputRights (s : Cpu) (a : Authority) (off : Nat) (wire : ByteArray) : Prop where
  read : ∀ j n, j + n ≤ 3208 → DataPermitted a ⟨false, outputBase s + BitVec.ofNat 64 j, n⟩
  write : ∀ j n, j + n ≤ 3208 → DataPermitted a ⟨true, outputBase s + BitVec.ofNat 64 j, n⟩
  localApart : ∀ i < 56, ¬(clearOutput s).Contains (localBase s + BitVec.ofNat 64 i)
  tableApart : ∀ i < 9624, ¬(clearOutput s).Contains (itemsPtr s + BitVec.ofNat 64 i)
  inputApart : ∀ i < wire.size, ¬(clearOutput s).Contains (dataBase s off + BitVec.ofNat 64 i)

def ChangesOnly (m m' : Mem) (dst : Val) (n : Nat) : Prop :=
  ∀ p, (∀ i < n, p ≠ dst + BitVec.ofNat 64 i) → m'.read p = m.read p

variable {s t : Cpu} {base : Val} {layout : LinkLayout} {a : Authority} {off j k n : Nat}
  {wire : ByteArray} {m m' : Mem} {dst : Val}

theorem changes_word (m : Mem) (dst value : Val) : ChangesOnly m (m.writeSize .q dst value) dst 8 :=
  fun _ away => writeN_outside _ _ _ _ _ away

theorem ChangesOnly.away (c : ChangesOnly m m' dst n)
    (start : Val) (len : Nat) (sep : ∀ i < len, ∀ k < n,
      start + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 k) : Unchanged m m' start len :=
  fun i hi => c _ (sep i hi)

theorem ChangesOnly.output (c : ChangesOnly m m' (outputBase s + BitVec.ofNat 64 j) n)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (fit : j + n ≤ 3208) : KeepsFrame s m m' ∧ Unchanged m m' (dataBase s off) wire.size := by
  have keep (ptr : Val) (len : Nat) (apart : ∀ i < len, ¬(clearOutput s).Contains
      (ptr + BitVec.ofNat 64 i)) : Unchanged m m' ptr len := by
    apply c.away
    intro i hi b hb eq
    apply apart i hi
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in h.outputValid (by change j + b < 3208; omega)
  exact ⟨⟨keep _ _ o.localApart,
    keep _ _ fun _ hi => h.separateOutput _ (offset_in h.window hi), keep _ _ o.tableApart⟩,
    keep _ _ o.inputApart⟩

theorem ChangesOnly.same_word (c : ChangesOnly m m' (dst + BitVec.ofNat 64 j) n)
    (fit : j + n ≤ 3208) (bound : k + 8 ≤ 3208) (apart : k + 8 ≤ j ∨ j + n ≤ k) :
    m'.readSize .q (dst + BitVec.ofNat 64 k) = m.readSize .q (dst + BitVec.ofNat 64 k) := by
  apply Mem.readN_congr
  intro i hi
  change i < 8 at hi
  apply c
  intro b hb
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  intro eq
  have cancel (x y z : Val) (same : x + y = x + z) : y = z := by bv_omega
  have same := congrArg BitVec.toNat (cancel _ _ _ eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at same
  omega

end Discv5.ENRDecode.X86_64
