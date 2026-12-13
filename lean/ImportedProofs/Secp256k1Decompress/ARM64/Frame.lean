import ImportedProofs.Secp256k1Decompress.ARM64.Replay
import Proofs.ARM64.ImportedZeroPad

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (localInstruction local_cases extraScalar)

private def OutsideStores (op : Arm64.Instr) (s : Arm64.State) (p : Word) : Prop :=
  ¬ (observedAccessEvent (instructionObservation op s)).writes p

private theorem cell_outside_write (m : Arm64.Memory) (size : Arm64.MemWidth) (base p value : Word)
    (outside : ∀ i < size.bytes, p ≠ base + BitVec.ofNat 64 i) :
    (m.writeSized size base value).cells p = m.cells p := by
  have far : size.bytes ≤ (p - base).toNat := by
    by_contra! h
    exact (outside _ h) (address_reconstruct base p).symm
  cases size with
  | B8 =>
    have h0 := outside 0 (by decide)
    simp [Arm64.Memory.writeSized, Arm64.Memory.write8, BitVec.add_zero] at h0 ⊢
    simp [h0]
  | H16 =>
    have h0 : p ≠ base := by simpa using outside 0 (by decide)
    have h1 : p ≠ base + 1#64 := outside 1 (by decide)
    simp [Arm64.Memory.writeSized, Arm64.Memory.write16, Arm64.Memory.write8, h0, h1]
  | W32 => exact write32_cells_outside _ _ _ _ far
  | X64 => exact write64_cells_outside _ _ _ _ far

private theorem write_address {op : Arm64.Instr} {s : Arm64.State} {p base : Word} {bytes : Nat}
    (outside : OutsideStores op s p)
    (seen : ⟨true, base, bytes⟩ ∈ dataAccesses op s) :
    ∀ i < bytes, p ≠ base + BitVec.ofNat 64 i := by
  intro i hi eq
  exact outside ⟨⟨true, base, bytes⟩, seen, rfl, i, hi, eq⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 11000000 in
set_option linter.unusedSimpArgs false in
private theorem operation_keeps_cell {op : Arm64.Instr} (s : Arm64.State) (p : Word)
    (allowed : Operation op) (outside : OutsideStores op s p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | call => rfl
  | pure h => rw [h.keepsMemory]
  | localStep h =>
    rcases local_cases h with ordinary | extra
    · cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at ordinary
      all_goals try solve |
        simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
          Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
          Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execLdr, Arm64.execLdp]
        repeat' split
        all_goals first | rfl | simp [Arm64.State.writeReg, Arm64.State.setPC]
      case str size rt addr =>
        have noWrite := write_address outside
          (show ⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ ∈ dataAccesses (.str size rt addr) s by
            simp [dataAccesses])
        simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
        repeat' split
        all_goals first | rfl | exact cell_outside_write _ _ _ _ _ noWrite
      case stp w rt1 rt2 addr =>
        have pair (size : Arm64.MemWidth) (step : Word)
            (first : ⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ ∈
              dataAccesses (.stp w rt1 rt2 addr) s)
            (second : ⟨true, (Arm64.evalAddrMode s addr).1 + step, size.bytes⟩ ∈
              dataAccesses (.stp w rt1 rt2 addr) s) :
            ((s.mem.writeSized size (Arm64.evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
              size ((Arm64.evalAddrMode s addr).1 + step) (s.readReg64 rt2)).cells p = s.mem.cells p :=
          (cell_outside_write _ _ _ _ _ (write_address outside second)).trans
            (cell_outside_write _ _ _ _ _ (write_address outside first))
        cases w
        · have kept := pair .W32 4#64 (by simp [dataAccesses]) (by simp [dataAccesses])
          simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
          repeat' split
          all_goals first | rfl | exact kept
        · have kept := pair .X64 8#64 (by simp [dataAccesses]) (by simp [dataAccesses])
          simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
          repeat' split
          all_goals first | rfl | exact kept
    · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
      all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3,
        Arm64.execCondSelect]
      all_goals repeat' split <;> rfl

/-- Serial writes are confined to the exact addresses in the execution observations. -/
theorem serial_frame {ι : Type} {programs : ι → Arm64.Program} {s t : Arm64.State}
    {events : List InstructionObservation} (run : LinkedExecution programs s events t)
    (scope : BorrowScope) (authorized : ∀ e ∈ events, CallAccess scope (observedAccessEvent e))
    (p : Word) (outside : ¬ scope.exclusive p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s _ op _ events form _ _ _ _ ih =>
    have seen := authorized _ List.mem_cons_self
    have unchanged := operation_keeps_cell s p form (fun write => outside (seen.2.1 p write))
    exact (ih (fun e h => authorized e (List.mem_cons_of_mem _ h))).trans unchanged

private theorem write_keeps_read (m : Arm64.Memory) (size : Arm64.MemWidth) (base value p : Word)
    (n : Nat) (read : m.canRead p n = true) :
    (m.writeSized size base value).canRead p n = true := by
  cases size with
  | B8 => exact canRead_write8 _ _ _ _ _ read
  | H16 =>
    apply canRead_write8
    exact canRead_write8 _ _ _ _ _ read
  | W32 => exact canRead_write32 _ _ _ _ _ read
  | X64 => exact canRead_write64 _ _ _ _ _ read

set_option maxRecDepth 18000 in
set_option maxHeartbeats 11000000 in
set_option linter.unusedSimpArgs false in
private theorem operation_keeps_read {op : Arm64.Instr} (s : Arm64.State) (p : Word) (n : Nat)
    (allowed : Operation op) (read : s.mem.canRead p n = true) :
    (execute op s).mem.canRead p n = true := by
  cases allowed with
  | call => exact read
  | pure h => rw [h.keepsMemory]; exact read
  | localStep h =>
    rcases local_cases h with ordinary | extra
    · cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at ordinary
      all_goals try solve |
        simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
          Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
          Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execLdr, Arm64.execLdp]
        repeat' split
        all_goals first | exact read | simpa [Arm64.State.writeReg, Arm64.State.setPC] using read
      case str size rt addr =>
        have kept := write_keeps_read s.mem size (Arm64.evalAddrMode s addr).1 (s.readReg64 rt) p n read
        simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
        repeat' split
        all_goals first | exact read | exact kept
      case stp w rt1 rt2 addr =>
        have pair (size : Arm64.MemWidth) (step : Word) :
            ((s.mem.writeSized size (Arm64.evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
              size ((Arm64.evalAddrMode s addr).1 + step) (s.readReg64 rt2)).canRead p n = true :=
          write_keeps_read _ _ _ _ _ _ (write_keeps_read _ _ _ _ _ _ read)
        cases w
        · have kept := pair .W32 4#64
          simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
          repeat' split
          all_goals first | exact read | exact kept
        · have kept := pair .X64 8#64
          simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
          repeat' split
          all_goals first | exact read | exact kept
    · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
      all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3,
        Arm64.execCondSelect]
      all_goals repeat' split <;> exact read

theorem serial_readable {ι : Type} {programs : ι → Arm64.Program} {s t : Arm64.State}
    {events : List InstructionObservation} (run : LinkedExecution programs s events t)
    (p : Word) (n : Nat) (read : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | step form _ _ _ _ ih => exact ih (operation_keeps_read _ _ _ form read)

end Discv5.Imported.Secp256k1Decompress.ARM64
