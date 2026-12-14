import ImportedProofs.Discv5ENRDecode.X86NameSize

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

def wireBits (wire : ByteArray) (j : Nat) : Nat → Val
  | 0 => 0
  | n+1 => (wireBits wire (j+1) n <<< 8) ||| wire.data[j]!.toBitVec.setWidth 64

theorem Payload.read_bits {m : Mem} {ptr : Val} (p : Payload a m ptr wire)
    (i n : Nat) (fit : i + n ≤ wire.size) :
    m.readN (ptr + BitVec.ofNat 64 i) n = wireBits wire i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have next : ptr + BitVec.ofNat 64 i + 1 = ptr + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl
    have inside : i < wire.size := by omega
    rw [Mem.readN, wireBits, next, ih _ (by omega), p.bytes i inside,
      getElem!_pos wire.data i (show i < wire.data.size from inside)]
    rfl

def packed (xs : List UInt8) : Val :=
  match xs with
  | [] => 0
  | b :: bs => (packed bs <<< 8) ||| b.toBitVec.setWidth 64

theorem packed_inj {xs ys : List UInt8} (len : xs.length = ys.length) (bound : xs.length ≤ 8)
    (eq : ∀ i < 8 * xs.length, (packed xs).getLsbD i = (packed ys).getLsbD i) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len bound eq
      have same : x = y := by
        apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have test := eq i (by omega)
        have inside : i < 64 := by omega
        simp [packed, hi, inside] at test
        exact test
      have rest : xs = ys := by
        apply ih len (by omega)
        intro i hi
        have test := eq (i+8) (by omega)
        have inside : i + 8 < 64 := by omega
        have high : 8 ≤ i + 8 := by omega
        simp [packed, high, inside] at test
        exact test
      rw [same, rest]

end Discv5.ENRDecode.X86_64
