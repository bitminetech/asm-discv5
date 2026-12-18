import Proofs.Discv5DeriveKeysPayload
import ImportedProofs.Discv5HKDFExpand.Reference

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_byte read64_byte)
open AES128GHASH.RV64 (octets)

theorem expand_entry (p : Address) (stack : Region) (i : Input) (secret : ByteArray) :
    Imported.HKDFExpand.Entry p (expandRegions p stack) (keyList i secret) (context i) 32
      (prk i secret) ⟨i.initiator.toArray⟩ ⟨i.recipient.toArray⟩ :=
  ⟨prk_size i secret, i.initiator.size_toArray, i.recipient.size_toArray, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem encoded_result {p : Address} {m : Memory} {data : ByteArray}
    (encoded : EncodedByteList m (p + 696#64) ⟨56, 24, data⟩) (len : data.size = 32) :
    octets m (p + 720#64) 32 = data.data.toList := by
  apply List.ext_getElem
  · rw [Array.length_toList]
    exact (by simp [octets] : (octets m (p + 720#64) 32).length = 32).trans len.symm
  · intro j left _
    have fit : j < data.size := by rw [len]; simpa [octets] using left
    have eq := encoded.bytes ⟨j, fit⟩
    change m.read8 (p + 696#64 + BitVec.ofNat 64 (24 + j)) =
      data[j]!.toBitVec at eq
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc p 696#64, getElem!_pos data _ fit,
      ByteArray.getElem_eq_getElem_data] at eq
    simp only [octets, List.getElem_map, List.getElem_range, Array.getElem_toList]
    exact congrArg UInt8.ofBitVec eq

theorem expand_payload {p status : Address} {m : Memory} {stack : Region} {i : Input}
    {secret : ByteArray}
    (result : Imported.HKDFExpand.result m (expandRegions p stack) (keyList i secret) (context i) 32 status) :
    status = 0 ∧ octets m (p + 720#64) 32 = (material i secret).data.toList := by
  have zero := ((expand_entry p stack i secret).output _ _ result).1
  have encoded : EncodedByteList m (p + 696#64) ⟨56, 24, material i secret⟩ := result.2 zero
  exact ⟨zero, encoded_result encoded (material_size i secret)⟩

def publish (m : Memory) (p dst : Address) :=
  writeWords m dst (fun j => m.read64 (p + 720#64 + BitVec.ofNat 64 (8 * j))) 4

theorem publish_outside (m : Memory) (p dst a : Address) (away : 32 ≤ (a - dst).toNat) :
    (publish m p dst).cells a = m.cells a :=
  writeWords_outside _ _ _ 4 _ away

theorem publish_byte (m : Memory) (p dst : Address) (j : Nat) (fit : j < 32) :
    (publish m p dst).read8 (dst + BitVec.ofNat 64 j) =
      m.read8 (p + 720#64 + BitVec.ofNat 64 j) := by
  let k : Fin 8 := ⟨j % 8, by omega⟩
  have eq := writeWords_byte m dst (fun t => m.read64 (p + 720#64 + BitVec.ofNat 64 (8 * t)))
    4 (j / 8) k (by omega) (by decide)
  have split : 8 * (j / 8) + k.val = j := by dsimp [k]; omega
  rw [read64_byte, BitVec.add_assoc dst, BitVec.add_assoc (p + 720#64),
    ← BitVec.ofNat_add, split] at eq
  exact eq

theorem publish_bytes (m : Memory) (p dst : Address) :
    octets (publish m p dst) dst 32 = octets m (p + 720#64) 32 := by
  apply List.ext_getElem
  · simp [octets]
  · intro j left _
    have fit : j < 32 := by simpa [octets] using left
    simp only [octets, List.getElem_map, List.getElem_range, publish_byte _ _ _ _ fit]

end Discv5.DeriveKeys
