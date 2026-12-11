import ImportedProofs.Discv5ReseedARM64.Frame

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported

def headerWord : Nat → Word
  | 0 => 88
  | 1 => 24
  | _ => 64

def withHeader (s : State) : State :=
  let t := s.writeReg64 .x9 88
  let t := t.writeReg64 .x9 24
  let t := t.writeReg64 .x9 64
  (t.setMem (writeWords s.mem s.sp headerWord 3)).setPC (s.pc + 24)

theorem run_decoded_append (left right : List Instr) (s : State) :
    runDecoded (left ++ right) s = runDecoded right (runDecoded left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih _

private theorem aligned_setPC (s : State) (address : Word) : (s.setPC address).spAligned = s.spAligned := rfl

set_option maxRecDepth 8192 in
theorem run_header (s : State) (branch : BitVec 32)
    (aligned : s.spAligned = true)
    (write0 : s.mem.canWrite s.sp 8 = true)
    (write1 : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (write2 : s.mem.canWrite (s.sp + 16#64) 8 = true) :
    runWords (header branch) s = some (withHeader s) := by
  rw [runWords_decode, exact_header]
  change some (runDecoded _ s) = _
  rw [run_decoded_append, run_decoded_append]
  rw [write_header_field _ _ _ aligned (by simpa using write0)]
  rw [write_header_field _ 24 8]
  rotate_left
  · simpa using aligned
  · simp only [locality_mem_setMem, sp_set_mem, sp_advance, Arm64.Reg.x9, sp_write_gpr, canWrite_write64]
    exact write1
  rw [write_header_field _ 64 16]
  rotate_left
  · simpa using aligned
  · simp only [locality_mem_setMem, sp_set_mem, sp_advance, Arm64.Reg.x9, sp_write_gpr, canWrite_write64]
    exact write2
  simp [withHeader, writeWords, headerWord]
  simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.setMem, Arm64.State.writeReg64, BitVec.add_assoc]

theorem header_words (s : State) :
    (withHeader s).mem.read64 s.sp = 88#64 ∧
    (withHeader s).mem.read64 (s.sp + 8#64) = 24#64 ∧
    (withHeader s).mem.read64 (s.sp + 16#64) = 64#64 := by
  have one := writeWords_word s.mem s.sp headerWord 3 0 (by decide) (by decide)
  have two := writeWords_word s.mem s.sp headerWord 3 1 (by decide) (by decide)
  have three := writeWords_word s.mem s.sp headerWord 3 2 (by decide) (by decide)
  change (writeWords s.mem s.sp headerWord 3).read64 s.sp = 88#64 ∧
    (writeWords s.mem s.sp headerWord 3).read64 (s.sp + 8#64) = 24#64 ∧
    (writeWords s.mem s.sp headerWord 3).read64 (s.sp + 16#64) = 64#64
  exact ⟨by simpa [headerWord] using one, two, three⟩

end Discv5.Reseed.ARM64
