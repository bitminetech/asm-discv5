import ImportedProofs.Discv5PacketDecode.X86_64.Layout

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.AES128CTR.X86_64
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private def returnBytes : List UInt8 :=
  (List.range 8).map fun j => archiveTemplate[192 + j]!

private def mismatch : List UInt8 → List UInt8 → Bool
  | x :: xs, y :: ys => (x != y) || mismatch xs ys
  | _, _ => false

private def excluded : List UInt8 → Bool
  | [] => true
  | x :: xs => mismatch returnBytes (x :: xs) && excluded xs

private theorem checked (r : CtrRoutine) :
    excluded (r.bytes.flatMap Array.toList) = true := by
  cases r <;> decide +kernel

private theorem mismatch_at (stream : List UInt8) (i : Nat) (present : i < stream.length)
    (outside : excluded stream = true) : mismatch returnBytes (stream.drop i) = true := by
  induction stream generalizing i with
  | nil => simp at present
  | cons byte tail ih =>
    simp only [excluded, Bool.and_eq_true] at outside
    obtain ⟨head, rest⟩ := outside
    cases i with
    | zero => exact head
    | succ i => exact ih i (by simpa using present) rest

private theorem mismatch_index (prefixBytes stream : List UInt8) (bad : mismatch prefixBytes stream = true) :
    ∃ j, j < prefixBytes.length ∧ j < stream.length ∧ prefixBytes[j]! ≠ stream[j]! := by
  induction prefixBytes generalizing stream with
  | nil => simp [mismatch] at bad
  | cons left xs ih =>
    cases stream with
    | nil => simp [mismatch] at bad
    | cons right ys =>
      simp only [mismatch, Bool.or_eq_true] at bad
      rcases bad with different | later
      · exact ⟨0, by simp, by simp, by simpa using different⟩
      · obtain ⟨j, high, low, pair⟩ := ih ys later
        exact ⟨j+1, by simpa using high, by simpa using low, pair⟩

private theorem fixed_return_bytes :
    ∀ j ∈ List.range 8, 192 + j < extent ∧
      ∀ site ∈ calls, ¬(site < 192 + j ∧ 192 + j ≤ site + 4) := by
  decide +kernel

theorem return_outside_ctr {p : Program} {s : Cpu} (images : Images p s)
    (r : CtrRoutine) (i : Nat) (inside : i < byteLength r.bytes) :
    p.wrapper + 192#64 ≠ p.ctr + BitVec.ofNat 64 (r.offset + i) := by
  intro same
  let bytes := r.bytes.flatMap Array.toList
  have hit : i < bytes.length := inside
  obtain ⟨j, near, onStream, different⟩ := mismatch_index returnBytes (bytes.drop i)
    (mismatch_at bytes i hit (checked r))
  have near' : j < 8 := by simpa only [returnBytes, List.length_map, List.length_range] using near
  obtain ⟨fixed, unpatched⟩ := fixed_return_bytes j (List.mem_range.mpr near')
  have left := images.wrapper (192 + j) fixed
  rw [image_unchanged p.calls (192 + j) fixed unpatched] at left
  have fit : i + j < byteLength r.bytes := by
    rw [List.length_drop] at onStream
    change i + j < bytes.length
    omega
  have right : UInt8.ofBitVec (s.mem.read (r.address p.ctr + BitVec.ofNat 64 (i + j))) = bytes[i+j]! :=
    images.ctr r (i + j) fit
  have loc : r.address p.ctr + BitVec.ofNat 64 (i + j) = p.wrapper + BitVec.ofNat 64 (192+j) := by
    simp only [CtrRoutine.address, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [← show p.wrapper + 192#64 = p.ctr + BitVec.ofNat 64 r.offset + BitVec.ofNat 64 i by
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using same]
  rw [loc, left, UInt8.ofBitVec_toBitVec] at right
  rw [getElem!_pos returnBytes j near, getElem!_pos (bytes.drop i) j onStream] at different
  rw [List.getElem_drop] at different
  simp only [returnBytes, List.getElem_map, List.getElem_range] at different
  exact different (right.trans (getElem!_pos bytes (i+j) fit))

end Discv5.PacketDecode.X86_64
