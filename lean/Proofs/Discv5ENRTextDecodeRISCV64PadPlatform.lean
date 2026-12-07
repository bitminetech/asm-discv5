import Proofs.Discv5ENRTextDecodeRISCV64Pad
import Proofs.Discv5ENRTextDecodeRISCV64ReadyPlatform
import Proofs.Discv5ENRTextEthLibLists

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)
open Discv5.ENRTextDecode.EthLibBridge (zeroUnused canonical_last last_sextet)

def padByte (bytes : List (BitVec 8)) : BitVec 8 := bytes.getLast?.getD 0

theorem originalBodyLength_nat {p : Placement} {s : Machine} {input : Address}
    (bound : (countWord p s input).toNat < 2^62) :
    (originalBodyLength p s input).toNat = (originalBody p s input).length := by
  rw [originalBodyLength, BitVec.toNat_ofNat, body_length_numeric, Nat.mod_eq_of_lt (by omega)]

theorem pad_tail_span {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) (pos : 0 < (originalBody p s input).length) :
    Span (inputRegion p s input)
      (padTailAddress (originalBodyPtr p s input) (originalBody p s input).length) 1 := by
  unfold padTailAddress originalBodyPtr
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  apply input_byte_span h
  rw [body_length_numeric] at pos ⊢
  omega

theorem pad_tail_succ {p : Placement} {s : Machine} {input : Address}
    (pos : 0 < (originalBody p s input).length) :
    originalBodyPtr p s input + originalBodyLength p s input =
      padTailAddress (originalBodyPtr p s input) (originalBody p s input).length + 1#64 := by
  unfold padTailAddress originalBodyLength
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have bodySize := body_length_numeric p s input
  rw [← bodySize, Nat.sub_add_cancel pos]

theorem pad_tail_byte {p : Placement} {s : Machine} {input : Address}
    (pos : 0 < (originalBody p s input).length) :
    virtualMemory p s (padTailAddress (originalBodyPtr p s input) (originalBody p s input).length) =
      padByte (originalBody p s input) := by
  let body := originalBody p s input
  have fit : body.length - 1 < body.length := by
    change 0 < body.length at pos
    omega
  have read := body_snapshot p s input (body.length - 1) fit
  unfold padTailAddress padByte
  rw [Nat.zero_add] at read
  rw [read, List.getLast?_eq_getElem?]
  exact (congrArg (fun b : Option (BitVec 8) => b.getD 0) (List.getElem?_eq_getElem fit)).symm

theorem pad_platform {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (start : PadAt p s t base output 57)
    (len : GPR.x19.get t = some (originalBodyLength p s input))
    (ptr : GPR.x9.get t = some (originalBodyPtr p s input)) :
    let bytes := originalBody p s input
    let length := originalBodyLength p s input
    let byte := padByte bytes
    let address := padTailAddress (originalBodyPtr p s input) bytes.length
    ∃ u, PadPath base t (padTrace base length address byte) u ∧
      PadAt p s u base output (if padAllows length byte then 141 else 106) := by
  intro bytes length byte address
  have size := originalBodyLength_nat (input_count_bound platform.extents)
  have positive (notSkipped : padSkipped length = false) : 0 < bytes.length := by
    have ge : ¬ length.toNat % 4 < 2 := fun h => by
      have same := (padSkipped_iff length).mpr h
      rw [notSkipped] at same
      contradiction
    change length.toNat = bytes.length at size
    omega
  obtain ⟨u, replay, atPC⟩ := pad_checked (addr:=address) start platform len ptr
    (fun skip => ⟨pad_tail_succ (positive skip),pad_tail_span platform.extents (positive skip)⟩)
  cases skipped : padSkipped length
  · have last : (codeView p t).byteAt address = byte := by
      change virtualMemory p t address = byte
      have inside := pad_tail_span platform.extents (positive skipped) 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at inside
      exact (platform.virtualInput start.frame inside).trans (pad_tail_byte (positive skipped))
    rw [last] at replay atPC
    exact ⟨u,replay,atPC⟩
  · have skip : padSkipped (originalBodyLength p s input) = true := skipped
    exact ⟨u, by simpa only [padTrace, skipped, skip, Bool.true_eq, ↓reduceIte, List.append_nil] using replay,
      by simpa only [padAllows, skipped, skip, Bool.true_or] using atPC⟩

private theorem pc_events_length (base : Address) (xs : List Nat) :
    (pcEvents base xs).length = xs.length := List.length_map (pcEvent base)

theorem pad_trace_length (base length addr : Address) (byte : BitVec 8) :
    (padTrace base length addr byte).length ≤ 19 := by
  have classBound : (padClassTrace base byte).length ≤ 9 := by
    unfold padClassTrace
    rw [List.length_append, pc_events_length]
    split
    · decide
    · rw [List.length_append, pc_events_length]
      split
      · decide
      · rw [pc_events_length]
        decide
  have maskBound : (padMaskTrace base length (padRank byte)).length ≤ 5 := by
    unfold padMaskTrace
    rw [List.length_append, pc_events_length]
    split
    · rw [pc_events_length]
      decide
    · rw [pc_events_length, List.length_append]
      split <;> decide
  unfold padTrace padHeadTrace
  rw [List.length_append, pc_events_length]
  split
  · decide
  · rw [List.length_append, List.length_append]
    split <;> simp only [List.length_nil, List.length_cons] <;> omega

theorem pad_canonical_of_list {body : List (BitVec 8)} {digits : List (BitVec 6)} {length : Address}
    (parsed : body.mapM alphabet = some digits) (size : length.toNat = body.length) :
    padAllows length (padByte body) = true ↔ zeroUnused digits := by
  have sizeDigits := map_alphabet_length parsed
  rw [canonical_last, sizeDigits]
  by_cases full : body.length % 4 < 2
  · have skip := (padSkipped_iff length).mpr (size ▸ full)
    simp [padAllows, skip, full]
  · have skip : padSkipped length = false := by
      cases h : padSkipped length
      · rfl
      · exact (full (size ▸ (padSkipped_iff length).mp h)).elim
    rw [if_neg full]
    have positive : 0 < digits.length := by omega
    cases tail : digits.getLast? with
    | none =>
      have empty := List.getLast?_eq_none_iff.mp tail
      simp [empty] at positive
    | some digit =>
      have known := last_sextet body digits parsed
      have byteParsed : alphabet (padByte body) = some digit := by
        unfold padByte
        cases h : body.getLast? <;> simp [tail, h] at known ⊢
        exact known.symm
      have bits := pad_rank_matches (padByte body) digit byteParsed (padOdd length)
      have parity : (if padOdd length then 4 else 16) =
          (if body.length % 2 = 0 then 16 else 4) := by
        cases odd : padOdd length
        · have even := (padOdd_iff length).mp odd
          simp [size] at even
          simp [even]
        · have notEven : body.length % 2 ≠ 0 := by
            intro even
            have impossible := (padOdd_iff length).mpr (size ▸ even)
            rw [impossible] at odd
            contradiction
          simp [notEven]
      rw [parity] at bits
      simpa [padAllows, skip, padFits, Guard.test] using bits

end Discv5.ENRTextDecode.RISCV64
