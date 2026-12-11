import ImportedProofs.Discv5HashARM64.Source

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Discv5.Copy.ARM64 (Within)

theorem header_address {s : State} (entry : StackEntry s) :
    (stackPayloadAddress s).toNat = (stackInputAddress s).toNat + 24 := by
  have ⟨valid, _⟩ := stack_spot entry 432 328 (by decide) (by decide)
  change (stackInputAddress s).toNat + 328 ≤ 2^64 at valid
  change (stackInputAddress s + 24#64).toNat = _
  rw [BitVec.toNat_add, show (24#64 : Address).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem header_preserved_after_copy {base target : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) out events) :
    ∀ p, (headerRegion s).Contains p → out.mem.cells p = (copyArguments s).mem.cells p := by
  have safety := _root_.ARM64.discv5_copy.equal.memorySafety (copyState s target) out events (copy_entry entry) done
  obtain ⟨valid, _⟩ := payload_valid entry.stack entry.limit
  intro p header
  apply safety.2.1
  intro destination
  have inPayload : (payloadRegion s).Contains p := region_of_within (payloadRegion s) valid destination
  change (stackPayloadAddress s).toNat ≤ p.toNat ∧ _ at inPayload
  change (stackInputAddress s).toNat ≤ p.toNat ∧ p.toNat < (stackInputAddress s).toNat + 24 at header
  rw [header_address entry.stack] at inPayload
  omega

theorem encoded_input_byte (s : State) (i : Nat) (valid : i < count s) :
    (input s)[i]!.toBitVec = s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i) := by
  have fits : i < (input s).size := by simpa only [input, rawInput_size] using valid
  rw [getElem!_pos (input s) i fits]
  change (((Vector.ofFn (n := count s) fun (j : Fin (count s)) =>
    UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 j.val))).toArray)[i]).toBitVec = _
  simp

theorem encoded_after_copy {base target : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) out events) :
    EncodedByteList out.mem (stackInputAddress s) (message s) := by
  have ⟨headerValid, _⟩ := stack_spot entry.stack 432 24 (by decide) (by decide)
  have read_header (i : Fin 3) : out.mem.read64 (stackInputAddress s + BitVec.ofNat 64 (8*i.val)) =
      headerWord (s.readReg64 .x1) i.val := by
    have same := read64_eq_of_cells (m := out.mem) (n := (copyArguments s).mem)
      (stackInputAddress s + BitVec.ofNat 64 (8*i.val)) (fun k => by
        apply header_preserved_after_copy entry done
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        apply caller_region_contains_offset (headerRegion s) headerValid
        have := i.isLt
        have := k.isLt
        change 8*i.val + k.val < 24
        omega)
    rw [same, copyArguments_memory]
    exact writeWords_word _ _ _ 3 i.val i.isLt (by decide)
  have header0 : out.mem.read64 (stackInputAddress s) = 328#64 := by
    simpa [headerWord] using read_header ⟨0, by decide⟩
  have header1 : out.mem.read64 (stackInputAddress s + 8#64) = 24#64 :=
    read_header ⟨1, by decide⟩
  have header2 : out.mem.read64 (stackInputAddress s + 16#64) = s.readReg64 .x1 :=
    read_header ⟨2, by decide⟩
  have size : (message s).bytes.size = (s.readReg64 .x1).toNat := by
    simp [message, stackInput, input]
  refine ⟨header0, header1, ?_, ?_⟩
  · rw [size, BitVec.ofNat_toNat]
    exact header2
  · intro i
    have fit : i.val < count s := by simpa only [size, count] using i.isLt
    have copied := copied_byte (copy_entry entry) done i.val fit
    change out.mem.read8 (stackInputAddress s + BitVec.ofNat 64 (24+i.val)) =
      (input s)[i.val]!.toBitVec
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, encoded_input_byte s i.val fit]
    have origin := caller_region_contains_offset (sourceRegion s) entry.sourceValid i.val fit
    exact copied.trans (read8_of_cell _ (prefix_exterior entry.stack (entry.sourceSeparate _ ⟨origin, ·⟩)))

end Discv5.Hash.ARM64
