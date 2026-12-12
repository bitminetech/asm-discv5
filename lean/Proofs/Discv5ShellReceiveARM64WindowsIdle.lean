import Requirements.Discv5ShellReceiveARM64WindowsEntry
import Proofs.Discv5ShellReceiveWindowsWords
import Proofs.Discv5BucketARM64Memory

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline

private abbrev r : BitVec 5 → Reg := .gpr

private def size : Instr := .moveWide .W64 .MOVZ (r 10) 24 0
private def kind : Instr := .moveWide .W64 .MOVZ (r 10) 8 0
private def status : Instr := .moveWide .W64 .MOVZ .x0 0 0
private def store (src : BitVec 5) (offset : Address) : Instr :=
  .str .X64 (r src) (.Offset (r 21) offset)

theorem idleDecode :
    ((words.drop 67).take 6).map decode =
      [size, store 10 0, kind, store 10 8, store 23 16, status].map some := by
  decide +kernel

def idleMemory (m : Memory) (pointer diagnostic : Address) : Memory :=
  ((m.write64 pointer 24).write64 (pointer + 8) 8).write64 (pointer + 16) diagnostic

def publishIdle (base : Address) (s : State) : State :=
  let p := program base
  let writtenSize := p.evalInst (store 10 0) (p.evalInst size s)
  let writtenKind := p.evalInst (store 10 8) (p.evalInst kind writtenSize)
  p.evalInst status (p.evalInst (store 23 16) writtenKind)

set_option linter.unusedSimpArgs false in
theorem publish_idle (base : Address) (s : State)
    (first : s.mem.canWrite (s.readReg64 (r 21)) 8 = true)
    (second : (s.mem.write64 (s.readReg64 (r 21)) 24).canWrite
      (s.readReg64 (r 21) + 8) 8 = true)
    (third : ((s.mem.write64 (s.readReg64 (r 21)) 24).write64
      (s.readReg64 (r 21) + 8) 8).canWrite (s.readReg64 (r 21) + 16) 8 = true) :
    let out := publishIdle base s
    out.mem = idleMemory s.mem (s.readReg64 (r 21)) (s.readReg64 (r 23)) ∧
    out.readReg64 .x0 = 0 ∧ out.pc = s.pc + 24 ∧ out.sp = s.sp := by
  change s.mem.canWrite (s.regs.regs 21#5) 8 = true at first
  change (s.mem.write64 (s.regs.regs 21#5) 24#64).canWrite
    (s.regs.regs 21#5 + 8#64) 8 = true at second
  change ((s.mem.write64 (s.regs.regs 21#5) 24#64).write64
    (s.regs.regs 21#5 + 8#64) 8#64).canWrite (s.regs.regs 21#5 + 16#64) 8 = true at third
  simp [publishIdle, size, kind, store, status, Program.evalInst, execInstWithSvc, execMoveWide,
    execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.setMem, State.advancePC,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
    Memory.writeSized, idleMemory, first, second, third, BitVec.add_assoc]

private theorem readOtherWord (m : Memory) (pointer value : Address)
    (reader writer : Nat) (readFits : reader + 8 ≤ 24) (writeFits : writer + 8 ≤ 24)
    (apart : reader + 8 ≤ writer ∨ writer + 8 ≤ reader) :
    (m.write64 (pointer + BitVec.ofNat 64 writer) value).read64
      (pointer + BitVec.ofNat 64 reader) = m.read64 (pointer + BitVec.ofNat 64 reader) := by
  apply Discv5.Bucket.ARM64.read64_write64_disjoint
  intro i hi
  rintro ⟨j, hj, eq⟩
  exact Discv5.ShellReceive.WindowsWait.headerWordsApart pointer reader writer i j
    readFits writeFits apart hi hj eq

theorem idle_memory_words (m : Memory) (pointer value : Address) :
    let written := idleMemory m pointer value
    written.read64 pointer = 24 ∧ written.read64 (pointer + 8) = 8 ∧
      written.read64 (pointer + 16) = value := by
  let sized := m.write64 pointer 24
  let tagged := sized.write64 (pointer + 8) 8
  have afterDiagSize := readOtherWord tagged pointer value 0 16 (by decide) (by decide) (by decide)
  have afterKindSize := readOtherWord sized pointer 8 0 8 (by decide) (by decide) (by decide)
  have afterDiagKind := readOtherWord tagged pointer value 8 16 (by decide) (by decide) (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at afterDiagSize afterKindSize afterDiagKind
  exact ⟨afterDiagSize.trans (afterKindSize.trans (Discv5.Bucket.ARM64.read64_write64 _ _ _)),
    afterDiagKind.trans (Discv5.Bucket.ARM64.read64_write64 _ _ _), Discv5.Bucket.ARM64.read64_write64 _ _ _⟩

end Discv5.ShellReceive.ARM64.Windows
