import ImportedProofs.Secp256k1Sign.RecordDigest
import Proofs.ARM64.ImportedPaddingFinish
import Proofs.ARM64.ImportedPaddingSuffix

namespace Discv5.RecordBuild

open Discv5.Baseline (Address)
open Arm64 (Memory)
open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne read8_of_cell)
open Discv5.Copy.ARM64 (read_written writeBytes_outside Within)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem Buffer.byte {m : Memory} {p : Address} {bs : Bytes} (buf : Buffer m p bs)
    (i : Nat) (fit : i < bs.length) :
    m.read8 (p + BitVec.ofNat 64 i) = bs[i] := by
  have eq := congrArg (fun xs => xs[i]?) buf.as_octets
  simp only [octets,List.getElem?_map,List.getElem?_eq_getElem (show i < (List.range bs.length).length by simpa using fit),
    List.getElem_range, Option.map_some,
    List.getElem?_eq_getElem fit,Option.some.injEq] at eq
  exact congrArg UInt8.toBitVec eq

def published (m : Memory) (base : Address) (bs : Bytes) : Memory :=
  (m.write64 (base + 184) (BitVec.ofNat 64 bs.length)).writeBytes (base + 192) bs

def stateAt (m : Memory) (base : Address) (off : Nat) :=
  m.read8 (base + BitVec.ofNat 64 off)

def StateEffect (m n : Memory) (base : Address) (answer : Option ByteArray) : Prop :=
  ∀ i < 2096, stateAt n base i = stateByte (stateAt m base) answer i

theorem StateKept.failed {m n : Memory} {base : Address} {x : Input} {sk : Vector UInt8 32}
    (kept : StateKept m n base) (code : (reference x sk).1 ≠ 0) :
    StateEffect m n base (reference x sk).2 := by
  intro i fit
  rw [unchanged x sk _ code]
  exact read8_of_cell _ (kept i fit)

private theorem outside_copy (base : Address) (i n : Nat)
    (fit : i < 2096) (small : n ≤ 300) (outside : i < 192 ∨ 192 + n ≤ i) :
    ¬Within (base + 192) n (base + BitVec.ofNat 64 i) := by
  rintro ⟨j,hj,eq⟩
  rw [BitVec.add_assoc,show (192 : Address) = BitVec.ofNat 64 192 from rfl,← BitVec.ofNat_add] at eq
  have equal : BitVec.ofNat 64 i = BitVec.ofNat 64 (192 + j) := by bv_omega
  have nat := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : 192+j < 2^64)] at nat
  omega

theorem published_effect (m : Memory) (base : Address) (bs : Bytes) (small : bs.length ≤ 300) :
    StateEffect m (published m base bs) base (some (pack bs)) := by
  intro i fit
  by_cases length : 184 ≤ i ∧ i < 192
  · let j : Fin 8 := ⟨i - 184,by omega⟩
    have place : i = 184 + j.val := by dsimp [j];omega
    have away := outside_copy base i bs.length fit small (.inl length.2)
    unfold published stateAt
    rw [read8_of_cell _ (writeBytes_outside _ _ _ bs away),place,record_length,pack_size,
      BitVec.ofNat_add,← BitVec.add_assoc]
    change (m.write64 (base + 184) _).read8 (base + 184 + BitVec.ofNat 64 j.val) = _
    rw [write64_byte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2^64)]
  by_cases record : 192 ≤ i ∧ i < 192 + bs.length
  · let j : Fin (pack bs).size := ⟨i - 192,by rw [pack_size];omega⟩
    have place : i = 192 + j.val := by dsimp [j];omega
    have data : Buffer (published m base bs) (base + 192) bs := read_written _ _ _ (by omega)
    have valid : j.val < bs.length := by simpa [pack_size] using j.isLt
    rw [place,record_byte,stateAt,BitVec.ofNat_add,← BitVec.add_assoc]
    change (published m base bs).read8 (base + 192 + BitVec.ofNat 64 j.val) = _
    rw [data.byte _ valid]
    simp [pack,ByteArray.getElem_eq_getElem_data]
  rw [outside _ _ _ (by rw [pack_size];omega)]
  have away := outside_copy base i bs.length fit small (by omega)
  unfold published stateAt
  rw [read8_of_cell _ (writeBytes_outside _ _ _ bs away)]
  apply read8_write64_outside_ne
  intro j eq
  rw [BitVec.add_assoc,show (184 : Address) = BitVec.ofNat 64 184 from rfl,← BitVec.ofNat_add] at eq
  have equal : BitVec.ofNat 64 i = BitVec.ofNat 64 (184 + j.val) := by bv_omega
  have nat := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : 184+j.val < 2^64)] at nat
  omega

end Discv5.RecordBuild
