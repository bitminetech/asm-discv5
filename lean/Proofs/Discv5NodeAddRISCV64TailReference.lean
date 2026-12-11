import Proofs.Discv5NodeAddRISCV64TailWrites
import Proofs.Discv5NodeAddRISCV64Prelude

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.IPLAN.RISCV64 (mapped_octet)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

theorem wordByte_eq (value : Address) (j : Nat) :
    wordByte value j = UInt8.ofBitVec ((value >>> (8*j)).setWidth 8) := by
  rfl

theorem endpointByte_eq (m : LinuxMapping) (address : Address) {j : Nat} (within : j < 32) :
    endpointByte (readEndpoint m address) j = UInt8.ofBitVec (m.byteAt (address + BitVec.ofNat 64 j)) := by
  unfold endpointByte readEndpoint
  dsimp only
  congr 1
  by_cases h0 : j < 8
  · simpa only [if_pos h0,Nat.mod_eq_of_lt h0] using mapped_octet m address j h0
  · rw [if_neg h0]
    have move (off : Nat) (sum : off + j % 8 = j) :
        address + BitVec.ofNat 64 off + BitVec.ofNat 64 (j % 8) = address + BitVec.ofNat 64 j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,sum]
    have fit := Nat.mod_lt j (by decide : 0 < 8)
    by_cases h1 : j < 16
    · rw [if_pos h1, mapped_octet _ _ _ fit]
      exact congrArg m.byteAt (move 8 (by omega))
    · rw [if_neg h1]
      by_cases h2 : j < 24
      · rw [if_pos h2, mapped_octet _ _ _ fit]
        exact congrArg m.byteAt (move 16 (by omega))
      · rw [if_neg h2, mapped_octet _ _ _ fit]
        exact congrArg m.byteAt (move 24 (by omega))

private theorem decoded_key_byte (p : Placement) (s : Machine) (enr : EthLib.Networking.Enr.Enr)
    (j : Nat) (fit : j < 33) :
    (decodedRecord p s enr).publicKey.toArray[j]! =
      UInt8.ofBitVec ((view p s).byteAt (enrBase s + 32#64 + BitVec.ofNat 64 j)) := by
  change (keyData p s).toArray[j]! = _
  rw [getElem!_pos ((keyData p s).toArray) j (by simpa using fit)]
  simp only [keyData,Vector.getElem_toArray,Vector.getElem_ofFn]

private theorem decoded_record_byte (p : Placement) (s : Machine) (enr : EthLib.Networking.Enr.Enr)
    (j : Nat) (fit : j < recordLength p s) :
    (decodedRecord p s enr).bytes[j]! =
      UInt8.ofBitVec ((view p s).byteAt (payloadBase p s + BitVec.ofNat 64 j)) := by
  change (recordData p s)[j]! = _
  unfold recordData
  rw [getElem!_pos _ j (by simpa using fit)]
  simp only [List.getElem_map,List.getElem_range]

theorem TailWrites.reference {p : Placement} {s t u : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (row : i < 442)
    (frame : Frame p s t) (ep : readEndpoint (view p t) (endpointBuffer s).base = (EndpointResult p s).2)
    (writes : TailWrites p s t u i enr) {j : Nat} (within : j < 448) :
    let slot := slotAddress (tableView p s) i
    UInt8.ofBitVec ((view p u).byteAt (slot + BitVec.ofNat 64 j)) =
      setPayload (decodedRecord p s enr) (EndpointResult p s).2
        (fun k => UInt8.ofBitVec ((view p t).byteAt (slot + BitVec.ofNat 64 k))) j := by
  obtain ⟨id,key,epState,seq,len,ident,keyPatch,endpoint,sequence,length,payload⟩ := writes.effects
  have bound := entry.recordBound.2
  have identAt := ident.slotRead (off := 0) entry row (by decide) within
  have keyAt := keyPatch.slotRead (off := 32) entry row (by decide) within
  have endpointAt := endpoint.slotRead (off := 72) entry row (by decide) within
  have seqAt := sequence.slotRead (off := 112) entry row (by decide) within
  have lenAt := length.slotRead (off := 136) entry row (by decide) within
  have payloadAt := payload.slotRead (off := 144) entry row (by omega) within
  dsimp only
  rw [payloadAt,lenAt,seqAt,endpointAt,keyAt,identAt]
  have dataLength : (decodedRecord p s enr).bytes.length = recordLength p s := by
    simp [decodedRecord,recordData]
  have keyOrigin (k : Nat) (hk : k < 33) :
      (view p id).byteAt (enrBase s + 32#64 + BitVec.ofNat 64 k) =
      (view p s).byteAt (enrBase s + 32#64 + BitVec.ofNat 64 k) := by
    obtain ⟨valid,_,_,inTable⟩ := slot_region entry row
    have enrWithin : (enrInput s).Contains (enrBase s + 32#64 + BitVec.ofNat 64 k) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
      exact offset_in_region (entry.readValid _ (by simp [readRegions])) (show 32+k < 128 by omega)
    let a := enrBase s + 32#64 + BitVec.ofNat 64 k
    have span : SpanOf (Writable p s) (slotAddress (tableView p s) i + 0#64) 32 := by
      intro n hn
      rw [BitVec.add_zero]
      exact slot_write_byte entry row n (show n < 448 by omega)
    have disjoint : ∀ n < 32, slotAddress (tableView p s) i + 0#64 + BitVec.ofNat 64 n ≠ a := by
      intro n hn alias
      rw [BitVec.add_zero] at alias
      exact (entry.outputApart (tableLoan p s) (by simp) (enrInput s) (by simp)) _
        (inTable _ (offset_in_region valid (show n < 448 by omega))) (alias.symm ▸ enrWithin)
    have same := ident.1.preserveByte (a := a) entry span
      (.inl ⟨enrInput s,by simp [readRegions],enrWithin⟩) disjoint
    exact same.trans (enr_input_unchanged entry frame enrWithin)
  unfold setPayload
  rw [dataLength]
  have epOrigin (k : Nat) (hk : k < 32) :
      (view p key).byteAt ((endpointBuffer s).base + BitVec.ofNat 64 k) =
      (view p t).byteAt ((endpointBuffer s).base + BitVec.ofNat 64 k) := by
    let a := (endpointBuffer s).base + BitVec.ofNat 64 k
    have geometry := endpoint_buffer_geometry entry
    have aStack : (stack s).Contains a := geometry.2.2 _ (offset_in_region geometry.1 hk)
    obtain ⟨valid,_,_,inTable⟩ := slot_region entry row
    have stable {v w : Machine} {off n : Nat} (fit : off+n ≤ 448)
        (effect : WritesWithin p v w (slotAddress (tableView p s) i + BitVec.ofNat 64 off) n) :
        (view p w).byteAt a = (view p v).byteAt a := by
      have validAt (k : Nat) (hk : k < n) :
          (⟨slotAddress (tableView p s) i,448⟩ : Region).Contains
            (slotAddress (tableView p s) i + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        exact offset_in_region valid (show off+k < 448 by omega)
      exact effect.preserveByte entry
        (fun j hj => ⟨tableLoan p s,by simp [writeRegions],inTable _ (validAt j hj)⟩)
        (.inr ⟨stack s,by simp [writeRegions],aStack⟩)
        (fun j hj alias => (entry.stackApart (tableLoan p s) (by simp)) _ aStack
          (inTable _ (alias ▸ validAt j hj)))
    exact (stable (off := 32) (by decide) keyPatch.1).trans (stable (off := 0) (by decide) ident.1)
  by_cases hId : j < 32
  · simp (disch := omega) only [if_pos,if_neg,Nat.zero_le,Nat.sub_zero,true_and]
    rw [enr_identifier_byte entry frame j hId]
    exact congrArg UInt8.ofBitVec (node_id_byte _ _ hId).symm
  by_cases hKey : j < 65
  · simp (disch := omega) only [if_pos,if_neg,Nat.zero_le,Nat.sub_zero,true_and]
    rw [keyOrigin (j-32) (by omega)]
    exact (decoded_key_byte p s enr (j-32) (by omega)).symm
  by_cases hEndpoint : 72 ≤ j ∧ j < 104
  · simp (disch := omega) only [if_pos,if_neg,Nat.zero_le,Nat.sub_zero,true_and]
    rw [epOrigin (j-72) (by omega),← ep]
    exact (endpointByte_eq _ _ (by omega)).symm
  by_cases hSeq : 112 ≤ j ∧ j < 120
  · simp (disch := omega) only [if_pos,if_neg,Nat.zero_le,Nat.sub_zero,true_and]
    exact (wordByte_eq _ _).symm
  by_cases hLen : 136 ≤ j ∧ j < 144
  · simp (disch := omega) only [if_pos,if_neg,Nat.zero_le,Nat.sub_zero,true_and]
    exact (wordByte_eq _ _).symm
  by_cases hPayload : 144 ≤ j ∧ j < 144 + recordLength p s
  · simp (disch := omega) only [if_pos,if_neg,Nat.zero_le,Nat.sub_zero,true_and]
    exact (decoded_record_byte p s enr (j-144) (by omega)).symm
  simp (disch := omega) only [if_neg,Nat.zero_le,Nat.sub_zero,true_and]

end Discv5.NodeAdd.RISCV64
