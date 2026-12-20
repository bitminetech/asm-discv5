import Proofs.Discv5IDVerifyARM64Native
import Proofs.Discv5IDVerifyOctets

namespace Discv5.IDVerify.ARM64

open Arm64
open AES128GHASH.RV64 (octets)

open Crypto.ARM64.Imported (memoryBytes32)

theorem digest_octets {m : Memory} {p : BitVec 64} {digest : Vector UInt8 32}
    (known : memoryBytes32 m p = digest.map UInt8.toBitVec) :
    octets m p 32 = digest.toList := by
  apply List.ext_getElem
  · simp [octets]
  · intro i hi hj
    have fit : i < 32 := by simpa using hj
    have byte := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) known
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at byte
    simp [octets, byte, UInt8.ofBitVec_toBitVec]

theorem octets_getElem (m : Memory) (p : BitVec 64) (n i : Nat) (fit : i < n) :
    (octets m p n)[i]'(by simpa [octets] using fit) =
      UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i)) := by
  simp [octets]

theorem octets_append (m : Memory) (p : BitVec 64) (n k : Nat) :
    octets m p (n + k) = octets m p n ++ octets m (p + BitVec.ofNat 64 n) k := by
  apply List.ext_getElem
  · simp [octets]
  · intro i hi hj
    by_cases left : i < n
    · have fit : i < (octets m p n).length := by simpa [octets] using left
      rw [List.getElem_append_left fit]
      simp [octets]
    · have offset : n + (i - n) = i := Nat.add_sub_of_le (Nat.le_of_not_gt left)
      rw [List.getElem_append_right (by simpa [octets] using Nat.le_of_not_gt left)]
      simp only [octets, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]

theorem octets_congr {m n : Memory} {p : BitVec 64} {size : Nat}
    (same : ∀ i < size, m.cells (p + BitVec.ofNat 64 i) = n.cells (p + BitVec.ofNat 64 i)) :
    octets m p size = octets n p size := by
  apply List.ext_getElem
  · simp [octets]
  · intro i hi _
    have fit : i < size := by simpa [octets] using hi
    simp only [octets, List.getElem_map, List.getElem_range, Memory.read8, same i fit]

theorem copied_octets {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (run : Discv5.Copy.ARM64.Completed s t trace) :
    octets t.mem (Discv5.Copy.ARM64.destination s) (Discv5.Copy.ARM64.size s) =
      octets s.mem (Discv5.Copy.ARM64.source s) (Discv5.Copy.ARM64.size s) := by
  apply List.ext_getElem
  · simp [octets]
  · intro i hi _
    have fit : i < Discv5.Copy.ARM64.size s := by simpa [octets] using hi
    rw [octets_getElem _ _ _ _ fit, octets_getElem _ _ _ _ fit]
    exact congrArg UInt8.ofBitVec (Discv5.Hash.ARM64.copied_byte entry run i fit)

theorem rawInput_octets (m : Memory) (p : BitVec 64) (n : Nat) :
    (Discv5.Hash.ARM64.rawInput m p n).data.toList = octets m p n := by
  apply List.ext_getElem
  · simp [Discv5.Hash.ARM64.rawInput, octets]
  · intro i hi hj
    have fit : i < n := by simpa [octets] using hj
    rw [octets_getElem _ _ _ _ fit]
    simp [Discv5.Hash.ARM64.rawInput]

theorem assembled_preimage (input : Input) (m : Memory) (p : BitVec 64)
    (domain : octets m p 27 = "discovery v5 identity proof".toUTF8.data.toList)
    (challenge : octets m (p + 27) 63 = input.challenge.toList)
    (ephemeral : octets m (p + 90) 33 = input.ephemeralKey.data.toList)
    (destination : octets m (p + 123) 32 = input.destination.toList) :
    Discv5.Hash.ARM64.rawInput m p 155 = input.preimage := by
  have bytes : ∀ {x y : ByteArray}, x.data.toList = y.data.toList → x = y := by
    intro x y h
    cases x
    cases y
    congr
    exact Array.toList_inj.mp h
  apply bytes
  rw [rawInput_octets]
  change octets m p (((27 + 63) + 33) + 32) = _
  rw [octets_append m p (27 + 63 + 33) 32, octets_append m p (27 + 63) 33,
    octets_append m p 27 63]
  rw [show BitVec.ofNat 64 (27 + 63 + 33) = 123 from rfl,
    show BitVec.ofNat 64 (27 + 63) = 90 from rfl, show BitVec.ofNat 64 27 = 27 from rfl,
    domain, challenge, ephemeral, destination]
  simp [Input.preimage, ByteArray.data_append, Vector.toList]

end Discv5.IDVerify.ARM64
