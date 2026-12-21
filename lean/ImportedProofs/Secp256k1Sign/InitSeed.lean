import ImportedProofs.Secp256k1Sign.InitState
import ImportedProofs.Secp256k1Sign.Payload

namespace Discv5.Init

open Arm64 (Memory)
open AES128GHASH.RV64 (octets)
open Discv5.IDSign (digest_octets)

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

def Slice (m : Memory) (p : BitVec 64) (n : Nat) (f : Nat → BitVec 8) : Prop :=
  ∀ i < n, m.read8 (p + BitVec.ofNat 64 i) = f i

structure SeedInput (m : Memory) (p q : BitVec 64) (c : Config) : Prop where
  key : Slice m p 32 (fun _ => 0)
  entropy : Slice m q 32 (octet c.entropy.toArray)

variable {m : Memory} {p q : BitVec 64} {c : Config} {v : Vector UInt8 32}

theorem octet_get (v : Vector UInt8 32) (i : Nat) (hi : i < 32) :
    octet v.toArray i = v[i].toBitVec := by
  have lt : i < v.toArray.size := by simpa using hi
  rw [octet,Array.getElem?_eq_getElem lt,Option.getD_some]
  rfl

theorem Slice.config_entropy (h : Slice m p 152 c.byte) :
    Slice m (p + 40#64) 32 (octet c.entropy.toArray) := by
  intro i hi
  have data := h (40+i) (by omega)
  rw [Config.byte,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show 40+i-40 = i by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at data
  exact data

theorem Slice.config_key (h : Slice m p 152 c.byte) :
    Slice m p 32 (octet c.key.toArray) := by
  intro i hi
  have data := h i (by omega)
  rw [Config.byte,if_pos hi] at data
  exact data

theorem Slice.vector (h : Slice m p 32 (octet v.toArray)) :
    (Vector.ofFn fun i : Fin 32 => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))) = v := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn,h i hi,octet_get v i hi]

theorem Slice.octets (h : Slice m p 32 (octet v.toArray)) :
    octets m p 32 = v.toList := by
  apply digest_octets
  apply Vector.ext
  intro i hi
  rw [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map,h i hi,octet_get v i hi]

theorem SeedInput.zeros (h : SeedInput m p q c) :
    Slice m p 32 (octet (Vector.replicate 32 (0 : UInt8)).toArray) := by
  intro i hi
  rw [h.key i hi,octet_get _ i hi,Vector.getElem_replicate]
  rfl

end Discv5.Init
