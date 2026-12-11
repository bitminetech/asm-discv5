import ImportedProofs.Discv5ReseedRISCV64.Wrapper
import ImportedProofs.Discv5ReseedRISCV64.LocalSafety

namespace Discv5.Reseed.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem stack_save_trace (locations : List (Reg × Nat)) (s : CPU) :
    dataTrace (locations.map wordsInstr) s =
      locations.map (fun slot => Access.write (s.reg 2 + BitVec.ofNat 64 slot.2) .double) := by
  induction locations generalizing s with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, dataTrace, wordsInstr, Op.accesses, List.cons_append, List.nil_append,
      ih, Instruction.step, Width.store, reg_write, reg_advance]

theorem save_trace (s : CPU) :
    dataTrace saveOps s =
      saveLocations.map (fun slot => Access.write (frame s + BitVec.ofNat 64 slot.2) .double) := by
  rw [show saveOps = (⟨.addi 2 2 (-208), 2⟩ : Instruction) :: saveLocations.map wordsInstr by decide +kernel]
  simp only [dataTrace, Op.accesses, List.nil_append, stack_save_trace]
  have sp : ((⟨.addi 2 2 (-208), 2⟩ : Instruction).step s).reg 2 = frame s := by
    simp [Instruction.step, reg_put, frame, BitVec.sub_eq_add_neg]
  rw [sp]

set_option linter.unusedSimpArgs false in
theorem header_trace (s : CPU) :
    dataTrace headerOps s = [Access.write (s.reg 2 + 112#64) .double,
      Access.write (s.reg 2 + 120#64) .double, Access.write (s.reg 2 + 128#64) .double] := by
  rw [show headerOps = [⟨.add 9 0 10, 2⟩, ⟨.addi 5 0 88, 4⟩, ⟨.store .double 5 2 112, 2⟩,
      ⟨.addi 5 0 24, 2⟩, ⟨.store .double 5 2 120, 2⟩, ⟨.addi 5 0 64, 4⟩, ⟨.store .double 5 2 128, 2⟩]
    by decide +kernel]
  simp (config := {decide := true}) only [dataTrace, Op.accesses, List.nil_append, List.cons_append,
    Instruction.step, Width.store, reg_put, reg_advance, reg_write, reg_zero, if_false]
  rfl

def keyAccess (sp keyState : Addr) (i : Nat) : List Access :=
  [.read (keyState + BitVec.ofNat 64 (112 + i)) .double, .write (sp + BitVec.ofNat 64 (136 + i)) .double]

set_option linter.unusedSimpArgs false in
theorem key_piece_trace (s : CPU) (i : Nat) :
    dataTrace (keyPiece i) s = keyAccess (s.reg 2) (s.reg 9) i := by
  simp (config := {decide := true}) only [keyPiece, dataTrace, Op.accesses, List.nil_append, List.cons_append,
    Instruction.step, Width.load, Width.store, reg_put, reg_advance, reg_write, keyAccess, if_false]

theorem key_pieces_trace (s : CPU) (offsets : List Nat) :
    dataTrace (offsets.flatMap keyPiece) s = offsets.flatMap (keyAccess (s.reg 2) (s.reg 9)) := by
  induction offsets generalizing s with
  | nil => rfl
  | cons off tail ih =>
    rw [List.flatMap_cons, dataTrace_append, key_piece_trace, key_piece, ih, List.flatMap_cons]
    have kept (r : Reg) (nonzero : r ≠ 0) (scratch : r ≠ 5) : (copyWord s off).reg r = s.reg r := by
      change (s.put 5 _).reg r = _
      simp only [reg_put, if_neg nonzero, if_neg scratch]
    rw [kept 2 (by decide) (by decide), kept 9 (by decide) (by decide)]

theorem key_trace (s : CPU) :
    dataTrace keyOps s = [0,8,16,24].flatMap (keyAccess (s.reg 2) (s.reg 9)) := by
  rw [key_words, key_pieces_trace]

theorem arguments_trace (s : CPU) : dataTrace copyArgs s = [] ∧ dataTrace shaArgs s = [] := by
  rw [show copyArgs = [⟨.addi 10 2 168, 2⟩, ⟨.addi 12 0 32, 4⟩] by decide +kernel]
  rw [show shaArgs = [⟨.addi 10 2 112, 2⟩, ⟨.addi 11 9 112, 4⟩] by decide +kernel]
  exact ⟨rfl,rfl⟩

theorem stack_restore_trace (locations : List (Reg × Nat)) (s : CPU)
    (apart : ∀ a ∈ locations, a.1 ≠ (2 : Reg)) :
    dataTrace (locations.map restoreInstruction) s =
      locations.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 slot.2) .double) := by
  induction locations generalizing s with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, dataTrace, restoreInstruction, Op.accesses, List.cons_append, List.nil_append]
    rw [ih _ (fun a h => apart a (List.mem_cons_of_mem _ h))]
    have sp : ((restoreInstruction head).step s).reg 2 = s.reg 2 := by
      simp only [restoreInstruction, Instruction.step, reg_put, reg_advance]
      exact if_neg (Ne.symm (apart head List.mem_cons_self))
    simp only [restoreInstruction] at sp
    rw [sp]

def prefixData (s : CPU) : List Access :=
  (saveLocations.map (fun slot => Access.write (frame s + BitVec.ofNat 64 slot.2) .double)) ++
    [Access.write (frame s + 112#64) .double, Access.write (frame s + 120#64) .double,
      Access.write (frame s + 128#64) .double] ++
    [0,8,16,24].flatMap (keyAccess (frame s) (s.reg 10))

theorem prefix_opcodes :
    prefixSites.filterMap projectedInstruction = saveOps ++ headerOps ++ keyOps ++ copyArgs := by
  decide +kernel

end Discv5.Reseed.RISCV64
