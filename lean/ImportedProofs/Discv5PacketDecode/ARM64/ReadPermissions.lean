import ImportedProofs.Discv5PacketDecode.ARM64.Native

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (localInstruction local_cases extraScalar)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem canRead_writeSized (m : Memory) (size : MemWidth) (a value p : Addr)
    (n : Nat) (read : m.canRead p n = true) :
    (m.writeSized size a value).canRead p n = true := by
  cases size with
  | B8 => exact canRead_write8 _ _ _ _ _ read
  | H16 =>
    unfold Memory.writeSized Memory.write16
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ read)
  | W32 => exact canRead_write32 _ _ _ _ _ read
  | X64 => exact canRead_write64 _ _ _ _ _ read

private theorem execStr_reads (size : MemWidth) (rt : Reg) (address : AddrMode) (s : State)
    (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) :
    (execStr size rt address s).mem.canRead p n = true := by
  simp only [execStr]
  repeat' split
  all_goals try exact read
  all_goals exact canRead_writeSized _ _ _ _ _ _ read

private theorem execStp_reads (width : RegWidth) (rt1 rt2 : Reg) (address : AddrMode) (s : State)
    (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) :
    (execStp width rt1 rt2 address s).mem.canRead p n = true := by
  simp only [execStp]
  repeat' split
  all_goals try exact read
  all_goals
    first
    | exact canRead_writeSized _ .W32 _ _ _ _ (canRead_writeSized _ .W32 _ _ _ _ read)
    | exact canRead_writeSized _ .X64 _ _ _ _ (canRead_writeSized _ .X64 _ _ _ _ read)

private theorem local_preserves_read (s : State) (op : Instr) (allowed : localInstruction op = true)
    (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) : (execute op s).mem.canRead p n = true := by
  rcases local_cases allowed with ordinary | extra
  · cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at ordinary
    case str size rt address => exact execStr_reads size rt address s p n read
    case stp width rt1 rt2 address => exact execStp_reads width rt1 rt2 address s p n read
    all_goals simp only [execute, execInstWithSvc, execLdr, execLdp, execAddSubImm, execLogicalImm, execMoveWide,
      execBitfield, execLogicalShift, execAddSubShift, execAddSubExt, execDataProc1]
    all_goals repeat' split
    all_goals exact read
  · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
    all_goals repeat' split
    all_goals exact read

theorem linked_preserves_read {Routine : Type} {image : Routine → Program} {s t : State}
    {events : List InstructionObservation} (run : LinkedExecution image s events t)
    (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | @step s t op routine events allowed live site fetched tail ih =>
    apply ih
    cases allowed with
    | localStep yes => exact local_preserves_read s op yes p n read
    | call => exact read
    | pure effect => simpa only [effect.keepsMemory] using read

private theorem canWrite_writeSized (m : Memory) (size : MemWidth) (a value p : Addr)
    (n : Nat) (read : m.canWrite p n = true) :
    (m.writeSized size a value).canWrite p n = true := by
  cases size with
  | B8 => simpa only [Memory.writeSized, canWrite_write8] using read
  | H16 =>
    unfold Memory.writeSized Memory.write16
    simpa only [Memory.writeSized, canWrite_write8] using read
  | W32 => simpa only [Memory.writeSized, canWrite_write32] using read
  | X64 => simpa only [Memory.writeSized, canWrite_write64] using read

private theorem execStr_writes (size : MemWidth) (rt : Reg) (address : AddrMode) (s : State)
    (p : Addr) (n : Nat) (read : s.mem.canWrite p n = true) :
    (execStr size rt address s).mem.canWrite p n = true := by
  simp only [execStr]
  repeat' split
  all_goals try exact read
  all_goals exact canWrite_writeSized _ _ _ _ _ _ read

private theorem execStp_writes (width : RegWidth) (rt1 rt2 : Reg) (address : AddrMode) (s : State)
    (p : Addr) (n : Nat) (read : s.mem.canWrite p n = true) :
    (execStp width rt1 rt2 address s).mem.canWrite p n = true := by
  simp only [execStp]
  repeat' split
  all_goals try exact read
  all_goals
    first
    | exact canWrite_writeSized _ .W32 _ _ _ _ (canWrite_writeSized _ .W32 _ _ _ _ read)
    | exact canWrite_writeSized _ .X64 _ _ _ _ (canWrite_writeSized _ .X64 _ _ _ _ read)

private theorem local_preserves_write (s : State) (op : Instr) (allowed : localInstruction op = true)
    (p : Addr) (n : Nat) (read : s.mem.canWrite p n = true) : (execute op s).mem.canWrite p n = true := by
  rcases local_cases allowed with ordinary | extra
  · cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at ordinary
    case str size rt address => exact execStr_writes size rt address s p n read
    case stp width rt1 rt2 address => exact execStp_writes width rt1 rt2 address s p n read
    all_goals simp only [execute, execInstWithSvc, execLdr, execLdp, execAddSubImm, execLogicalImm, execMoveWide,
      execBitfield, execLogicalShift, execAddSubShift, execAddSubExt, execDataProc1]
    all_goals repeat' split
    all_goals exact read
  · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
    all_goals repeat' split
    all_goals exact read

theorem linked_preserves_write {Routine : Type} {image : Routine → Program} {s t : State}
    {events : List InstructionObservation} (run : LinkedExecution image s events t)
    (p : Addr) (n : Nat) (read : s.mem.canWrite p n = true) : t.mem.canWrite p n = true := by
  induction run with
  | nil => exact read
  | @step s t op routine events allowed live site fetched tail ih =>
    apply ih
    cases allowed with
    | localStep yes => exact local_preserves_write s op yes p n read
    | call => exact read
    | pure effect => simpa only [effect.keepsMemory] using read

end Discv5.PacketDecode.ARM64
