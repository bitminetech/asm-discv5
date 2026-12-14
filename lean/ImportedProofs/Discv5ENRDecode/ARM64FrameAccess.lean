import ImportedProofs.Discv5ENRDecode.ARM64KeccakBlockAccess
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameEnterEvents frameReturnEvents decodedEvents)

theorem armFrameEnterNoReads (pc sp frame : BitVec 64) :
    ∀ e ∈ frameEnterEvents pc sp frame, (observationAccesses e).reads = [] := by
  intro event included
  obtain ⟨i, fits, exactEvent⟩ := List.mem_iff_getElem.mp included
  rw [← exactEvent]
  have bound : i < 7 := fits
  interval_cases i <;> rfl

theorem armFrameReturnReads (enterPC leavePC entrySP frame link : BitVec 64)
    (event : InstructionObservation) (included : event ∈ frameReturnEvents leavePC (entrySP - frame) frame link)
    (a : BitVec 64) (read : a ∈ (observationAccesses event).reads) :
    ∃ prior ∈ frameEnterEvents enterPC entrySP frame, a ∈ (observationAccesses prior).writes := by
  let enter := frameEnterEvents enterPC entrySP frame
  let saved (i : Fin 7) : InstructionObservation := enter[i.val]'i.isLt
  have includes (i : Fin 7) : saved i ∈ enter := List.getElem_mem i.isLt
  obtain ⟨i, fits, exactEvent⟩ := List.mem_iff_getElem.mp included
  rw [← exactEvent] at read
  have bound : i < 7 := fits
  interval_cases i
  · exact ⟨saved 6, includes 6, read⟩
  · exact ⟨saved 5, includes 5, read⟩
  · exact ⟨saved 4, includes 4, read⟩
  · exact ⟨saved 3, includes 3, read⟩
  · exact ⟨saved 2, includes 2, read⟩
  · exact ⟨saved 0, includes 0, read⟩
  · exact nomatch read

def wrapperNoRead : Instr → Bool
  | .addSubImm .. | .logicalShift .. | .moveWide .. | .cbz .. | .bl .. | .addSubShift ..
  | .dataProc1 .. | .dataProc2 .. | .addSubCarry .. | .condSelect .. | .bitfield .. | .logicalImm ..
  | .b .. | .bCond .. | .ret .. | .str .. | .stp .. | .adr .. => true
  | _ => false

theorem wrapperNoRead_instruction {op : Instr} (h : wrapperNoRead op = true) (s : State) :
    (observationAccesses (instructionObservation op s)).reads = [] := by
  cases op <;> simp only [wrapperNoRead, Bool.false_eq_true] at h
  all_goals simp [observationAccesses, instructionObservation, dataAccesses]

theorem wrapperNoRead_events {ops : List Instr} (h : ops.all wrapperNoRead = true) (s : State) :
    ∀ event ∈ decodedEvents ops s, (observationAccesses event).reads = [] := by
  induction ops generalizing s with
  | nil => simp [decodedEvents]
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro event member
      rcases List.mem_cons.mp member with rfl | later
      · exact wrapperNoRead_instruction h.1 s
      · exact ih h.2 _ event later


end Discv5.ENRDecode.ARM64
