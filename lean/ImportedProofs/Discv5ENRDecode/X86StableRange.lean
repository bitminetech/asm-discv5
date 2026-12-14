import ImportedProofs.Discv5ENRDecode.X86Emitted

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

open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : Cpu}
  {m last : Mem} {off : Nat} {flags : Val} {prev : Option Record} {result : Bool}

variable {m' : Mem} {j k len width : Nat} {pairs : List (ByteArray × Item)}
  {base : Val} {layout : LinkLayout} {a : Authority}

theorem Unchanged.subrange {ptr : Val} (h : Unchanged m m' ptr n) (bound : j + len ≤ n) :
    Unchanged m m' (ptr + BitVec.ofNat 64 j) len := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem ChangesOnly.subrange {ptr : Val} (h : ChangesOnly m m' (ptr + BitVec.ofNat 64 j) len)
    (fit : j + len ≤ 3208) (bound : k + width ≤ 3208) (apart : k + width ≤ j ∨ j + len ≤ k) :
    Unchanged m m' (ptr + BitVec.ofNat 64 k) width := by
  apply h.away
  intro i hi b hb
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj ptr).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem word_range (s : Cpu) (m : Mem) (j : Nat) (v : Val)
    (fit : j + 8 ≤ 3208) (bound : k + width ≤ 3208) (apart : k + width ≤ j ∨ j + 8 ≤ k) :
    Unchanged m (outputWrite s m j v) (outputBase s + BitVec.ofNat 64 k) width :=
  (changes_word m (outputBase s + BitVec.ofNat 64 j) v).subrange fit bound apart

theorem pair_range (s : Cpu) (m : Mem) (j : Nat) (v : Val) (room : n < 128)
    (fit : j + 4 ≤ 24) (bound : k + width ≤ 3208)
    (apart : k + width ≤ pairOffset n ∨ pairOffset n + 24 ≤ k) :
    Unchanged m (putField m (pairPtr s n) (BitVec.ofNat 64 j) v)
      (outputBase s + BitVec.ofNat 64 k) width := by
  have c : ChangesOnly m (putField m (pairPtr s n) (BitVec.ofNat 64 j) v)
      (outputBase s + BitVec.ofNat 64 (pairOffset n + j)) 4 := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact putField_only _ _ _ _
  exact c.subrange (by unfold pairOffset; omega) bound (by omega)

theorem pair_untouched (s : Cpu) (m : Mem) (key value : Record) (room : n < 128)
    (bound : k + width ≤ 3208) (apart : k + width ≤ pairOffset n ∨ pairOffset n + 24 ≤ k) :
    Unchanged m (pairMemory s m n key value) (outputBase s + BitVec.ofNat 64 k) width := by
  have slot (m : Mem) (j : Nat) (v : Val) (fit : j + 4 ≤ 24) := pair_range s m j v room fit bound apart
  have head : Unchanged m (headFields m (pairPtr s n) key value) (outputBase s + BitVec.ofNat 64 k) width :=
    ((slot m 0 _ (by decide)).trans (slot _ 4 _ (by decide))).trans (slot _ 16 _ (by decide))
  have tail (x y : Val) := head.trans ((slot _ 8 x (by decide)).trans (slot _ 12 y (by decide)))
  unfold pairMemory
  split <;> exact tail _ _

end Discv5.ENRDecode.X86_64
