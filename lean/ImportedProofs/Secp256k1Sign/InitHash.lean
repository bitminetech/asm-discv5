import ImportedProofs.Secp256k1Sign.InitEncoded
import ImportedProofs.Secp256k1Decompress.Publication

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open Discv5.Imported.Secp256k1Decompress (coordinateAt)
open AES128GHASH.RV64 (octets)
open Arm64 (Memory)

set_option maxRecDepth 25000
set_option maxHeartbeats 1900000
attribute [local irreducible] Point.mul

def Expanded (m : Memory) (p : BitVec 64) (d : Fn) := octets m p 64 = rawPoint d

def nodeId (d : Fn) := EthLib.Cryptography.Hash.Keccak.keccak256 (coordinates (Point.mul d Point.generator))

variable {m n : Memory} {p : BitVec 64} {c : Config} {d : Fn}

theorem expanded (pair : coordinateAt m p ++ coordinateAt m (p + 32#64) = rawPoint d) :
    Expanded m p d := by
  have coord (addr) : coordinateAt m addr = octets m addr 32 := by
    apply List.ext_getElem
    · simp [coordinateAt,octets]
    · intro i hi hj
      simp only [coordinateAt,octets,List.getElem_ofFn,List.getElem_map,List.getElem_range]
  have split (a b : Nat) :
      octets m p (a + b) = octets m p a ++ octets m (p + BitVec.ofNat 64 a) b := by
    simp only [octets,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,BitVec.ofNat_add,BitVec.add_assoc]
  rw [coord,coord] at pair
  exact (split 32 32).trans pair

theorem Expanded.keep (h : Expanded m p d)
    (same : ∀ i < 64, n.read8 (p + BitVec.ofNat 64 i) = m.read8 (p + BitVec.ofNat 64 i)) :
    Expanded n p d := by
  refine Eq.trans ?_ h
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (same i (List.mem_range.mp hi))

theorem Expanded.input (h : Expanded m p d) {bytes : ByteArray}
    (raw : bytes.data.toList = octets m p 64) :
    bytes = coordinates (Point.mul d Point.generator) :=
  ByteArray.ext (Array.toList_inj.mp (raw.trans h))

theorem Expanded.digest (h : Expanded m p d) (ok : c.scalar = some d)
    {bytes : Crypto.Reference.ByteList} (raw : bytes.bytes.data.toList = octets m p 64)
    (stack : bytes = Hash.stackInput bytes.bytes) :
    Crypto.Reference.keccak256 bytes = (0,nodeId d) := by
  have packed := stack.trans (congrArg Hash.stackInput (h.input raw))
  rw [packed]
  exact (identity ok).2

theorem initial_id (c : Config) (d : Fn) (wire : ByteArray) :
    (start c d wire).nodeId = nodeId d := rfl

end Discv5.Init
