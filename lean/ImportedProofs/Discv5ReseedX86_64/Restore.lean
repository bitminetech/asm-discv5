import ImportedProofs.Discv5ReseedX86_64.Permission

namespace Discv5.Reseed.X86_64
open X86
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option cbv.warning false

def deallocate : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩
def restoreReg (r : GPR) (width : Nat) : Instr := ⟨.pop .q (.reg r), width⟩
def ret : Instr := ⟨.ret, 1⟩

def restoreInstructions : List Instr :=
  [deallocate, restoreReg .r15 2, restoreReg .r14 2, restoreReg .r13 2, restoreReg .r12 2,
   restoreReg .rbp 1, restoreReg .rbx 1, ret]

theorem restore_decode : (offsets.drop 30).map (decode archive) = restoreInstructions.map some := by cbv

def restore (s : Cpu) : Cpu := restoreInstructions.foldl (fun c i => X86.step i c) s

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem deallocate_step (s : Cpu) (live : s.ms = none) :
    X86.step deallocate s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 104#64)
      rip := s.rip + 4#64
      flags := Flags.add .q (s.regs.get .rsp) 104#64 s.flags} := by
  simp [deallocate, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult]

theorem pop_step (s : Cpu) (live : s.ms = none) (r : GPR) (_reg : r ≠ .rsp) (width : Nat) :
    X86.step (restoreReg r width) s = {s with
      regs := (s.regs.set .rsp (s.regs.get .rsp + 8#64)).set r (s.mem.readSize .q (s.regs.get .rsp))
      rip := s.rip + BitVec.ofNat 64 width} := by
  simp [restoreReg, X86.step, Cpu.stopped, live, Cpu.popValue, Cpu.writeOperand,
    Cpu.readMem, Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView]

theorem ret_step (s : Cpu) (live : s.ms = none) (valid : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step ret s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
      rip := s.mem.readSize .q (s.regs.get .rsp)} := by
  simp [ret, X86.step, Cpu.stopped, live, Cpu.readMem, Cpu.setReg, Value.writeView, valid]

theorem restore_regs (s : Cpu) (live : s.ms = none)
    (valid : canonical (s.mem.readSize .q (s.regs.get .rsp + 152#64)) = true) :
    let finished := restore s
    finished.ms = none ∧ finished.mem = s.mem ∧
    finished.rip = s.mem.readSize .q (s.regs.get .rsp + 152#64) ∧
    finished.regs.get .rsp = s.regs.get .rsp + 160#64 ∧
    finished.regs.get .rbx = s.mem.readSize .q (s.regs.get .rsp + 144#64) ∧
    finished.regs.get .rbp = s.mem.readSize .q (s.regs.get .rsp + 136#64) ∧
    finished.regs.get .r12 = s.mem.readSize .q (s.regs.get .rsp + 128#64) ∧
    finished.regs.get .r13 = s.mem.readSize .q (s.regs.get .rsp + 120#64) ∧
    finished.regs.get .r14 = s.mem.readSize .q (s.regs.get .rsp + 112#64) ∧
    finished.regs.get .r15 = s.mem.readSize .q (s.regs.get .rsp + 104#64) := by
  simp [restore, restoreInstructions, deallocate_step, pop_step, ret_step, live,
    Regs.get_set_ne, BitVec.add_assoc, valid]

end Discv5.Reseed.X86_64
