import ImportedProofs.Secp256k1Sign.InitFields
import ImportedProofs.Secp256k1Sign.InitTransfer

namespace Discv5.Init

open Arm64 (Memory)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1PublicKey (privateBytesAt)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open AES128GHASH.RV64 (octets)
open RecordBuild.Change (Same window StateBytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul nodeId

variable {m n : Memory} {p q : Address} {c : Config} {d : Fn}

theorem compress_octets (m : Memory) (p : Address) :
    compressedAt m p = octets m p 33 := by
  apply List.ext_getElem
  · simp [compressedAt,octets]
  · intro i hi hj
    cases i with
    | zero => simp [compressedAt,octets]
    | succ i =>
      simp only [compressedAt,octets,List.getElem_cons_succ,List.getElem_ofFn,List.getElem_map,
        List.getElem_range,privateBytesAt]
      rw [Nat.add_comm i,BitVec.ofNat_add,BitVec.add_assoc]

theorem octets_slice {k : Nat} {bytes : Array UInt8}
    (h : octets m p k = bytes.toList) : Slice m p k (octet bytes) := by
  intro i hi
  have valid : i < (octets m p k).length := by simpa only [octets,List.length_map,List.length_range]
  rw [octet,← Array.getElem?_toList,← h,List.getElem?_eq_getElem valid]
  simp only [octets,List.getElem_map,List.getElem_range,Option.getD_some]

theorem Slice.privateKey (h : Slice m q 152 c.byte) : AES128GHASH.RV64.octets m q 32 = c.key.toList := by
  apply Slice.octets
  intro i hi
  rw [h _ (by omega),Config.byte,if_pos hi]

theorem Encoded.slice (h : Encoded m p d) :
    Slice m p 33 (octet (Point.mul d Point.generator).encodeCompressed.data) :=
  octets_slice ((compress_octets m p).symm.trans h)

theorem Encoded.keep (h : Encoded m p d)
    (same : ∀ i < 33, n.read8 (p + BitVec.ofNat 64 i) = m.read8 (p + BitVec.ofNat 64 i)) :
    Encoded n p d := by
  refine Eq.trans ?_ h
  rw [compress_octets,compress_octets]
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (same i (List.mem_range.mp hi))

def keys (c : Config) (d : Fn) : StateBytes :=
  fun i => if i < 65 then keyed c d i else 0

theorem keys_at {s : StateBytes}
    (privateKey : ∀ i < 32, s i = octet c.key.toArray i)
    (publicKey : ∀ i < 33, s (32 + i) = octet (Point.mul d Point.generator).encodeCompressed.data i)
    (blank : ∀ i < 2096, 65 ≤ i → s i = 0) :
    Same s (keys c d) := by
  intro i hi
  rw [keys]
  split
  · rw [keyed]
    split
    · exact privateKey _ (by omega)
    · simpa only [show 32 + (i-32) = i by omega] using publicKey (i-32) (by omega)
  · exact blank i hi (by omega)

theorem hashed {s t : StateBytes} (prev : Same s (keys c d))
    (node : ∀ i < 32, t (72 + i) = octet (nodeId d).toArray i)
    (frame : ∀ i < 2096, i < 72 ∨ 104 ≤ i → t i = s i) :
    Same t (keyed c d) := by
  intro i hi
  by_cases middle : 72 ≤ i ∧ i < 104
  · rw [keyed,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos middle.2]
    simpa only [show 72 + (i-72) = i by omega] using node (i-72) (by omega)
  · rw [frame i hi (by omega),prev i hi,keys]
    split
    · rfl
    · rw [keyed,if_neg (by omega),if_neg (by omega)]
      split
      · rfl
      · rw [if_neg (by omega)]

end Discv5.Init
