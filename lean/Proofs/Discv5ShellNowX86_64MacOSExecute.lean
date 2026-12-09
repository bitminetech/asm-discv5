import Proofs.Discv5ShellNowX86_64MacOSFetch
import Proofs.Discv5BucketX86_64Execute
import Proofs.Discv5BucketX86_64Memory
import X86.Theorems

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

def reserved (s : Cpu) : Cpu :=
  (((s.setFlags (Flags.sub .q s.regs.rsp 8 s.flags)).setReg .q .rsp
    (s.regs.rsp - 8)).setRip (s.rip + 4))

theorem reserve_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩ s = reserved s :=
  Discv5.Bucket.X86_64.immediate_sub s .rsp 8 4 live

theorem reserved_pc (s : Cpu) : (reserved s).rip = s.rip + 4 := by rfl
theorem reserved_sp (s : Cpu) : (reserved s).regs.rsp = s.regs.rsp - 8 := by
  simp [reserved, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Value.writeView]
theorem reserved_live (s : Cpu) : (reserved s).ms = s.ms := by rfl
theorem reserved_mem (s : Cpu) : (reserved s).mem = s.mem := by rfl

def arguments (s : Cpu) : Cpu :=
  ((reserved s).setReg .d .rdi 6).setRip (s.rip + 9)

theorem arguments_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rdi) (.imm 6),5⟩ (reserved s) = arguments s := by
  have active : (reserved s).ms = none := by simpa [reserved_live] using live
  rw [step_mov_reg_imm .d .rdi 6 active]
  simp [arguments, reserved_pc, BitVec.add_assoc, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask]

theorem arguments_pc (s : Cpu) : (arguments s).rip = s.rip + 9 := by rfl
theorem arguments_sp (s : Cpu) : (arguments s).regs.rsp = s.regs.rsp - 8 := by exact reserved_sp s
theorem arguments_live (s : Cpu) : (arguments s).ms = s.ms := by exact reserved_live s
theorem arguments_mem (s : Cpu) : (arguments s).mem = s.mem := by exact reserved_mem s
theorem arguments_clock (s : Cpu) : (arguments s).regs.rdi = 6 := by
  simp [arguments, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView, Value.trunc, Size.mask]

def callInstruction : Instr := ⟨.call (.indirect (.mem {ripRel := true, disp := 35881})),6⟩

def called (api : Val) (s : Cpu) : Cpu :=
  ((arguments s).push .q (s.rip + 15)).setRip api

theorem indirect_effect (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q (s.rip + 6 + 35881)) = true) :
    step callInstruction s = (s.push .q (s.rip + 6)).setRip (s.mem.readSize .q (s.rip + 6 + 35881)) := by
  simp [callInstruction, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem,
    Ea.addr, Ea.offset]
  simp_all

theorem call_effect {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    step callInstruction (arguments s) = called api s := by
  have active : (arguments s).ms = none := by simpa [arguments_live] using e.live
  have target : (arguments s).mem.readSize .q ((arguments s).rip + 6 + 35881) = api := by
    rw [arguments_pc, arguments_mem]
    simpa [importSlot, BitVec.add_assoc] using e.slotValue
  have canon : canonical ((arguments s).mem.readSize .q ((arguments s).rip + 6 + 35881)) = true := by
    rw [target]; exact e.apiExecutable.1
  rw [indirect_effect _ active canon, target]
  simp [called, arguments_pc, BitVec.add_assoc]

theorem called_pc (api : Val) (s : Cpu) : (called api s).rip = api := by rfl
theorem called_sp (api : Val) (s : Cpu) : (called api s).regs.rsp = s.regs.rsp - 16 := by
  simp [called, Cpu.setRip, Cpu.push, Cpu.writeMem, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, arguments, reserved, Cpu.setFlags, Size.bytes, BitVec.sub_eq_add_neg, BitVec.add_assoc]
theorem called_live (api : Val) (s : Cpu) : (called api s).ms = s.ms := by rfl
theorem called_clock (api : Val) (s : Cpu) : (called api s).regs.rdi = 6 := by exact arguments_clock s

theorem called_mem (api : Val) (s : Cpu) :
    (called api s).mem = s.mem.writeSize .q (s.regs.rsp - 16) (s.rip + 15) := by
  change (arguments s).mem.writeSize .q ((arguments s).regs.rsp - 8) (s.rip + 15) = _
  rw [arguments_mem, arguments_sp]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem call_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (a : Val) (outside : ¬(frame s.regs.rsp).Contains a) :
    (called api s).mem.read a = s.mem.read a := by
  rw [called_mem]
  unfold Mem.writeSize
  apply Discv5.ENREndpoint.X86_64.writeN_frame
  intro j fit eq
  change j < 8 at fit
  apply outside
  rw [eq]
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.frameValid j (by change j < 16; omega)

theorem called_return (api : Val) (s : Cpu) :
    (called api s).mem.readSize .q (called api s).regs.rsp = s.rip + 15 := by
  rw [called_sp, called_mem]
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

def returned (api : Val) (c : Completion) (s : Cpu) : Cpu := c.finish (called api s)
theorem returned_pc (api : Val) (c : Completion) (s : Cpu) : (returned api c s).rip = s.rip + 15 := by
  change (called api s).mem.readSize .q (called api s).regs.rsp = _
  exact called_return api s
theorem returned_sp (api : Val) (c : Completion) (s : Cpu) : (returned api c s).regs.rsp = s.regs.rsp - 8 := by
  change (called api s).regs.rsp + 8 = _
  rw [called_sp]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
theorem returned_live (api : Val) (c : Completion) (s : Cpu) : (returned api c s).ms = s.ms := by exact called_live api s
theorem returned_mem (api : Val) (c : Completion) (s : Cpu) : (returned api c s).mem = (called api s).mem := by rfl
theorem returned_value (api : Val) (c : Completion) (s : Cpu) : (returned api c s).regs.rax = c.value := by rfl

end Discv5.ShellNow.X86_64.MacOS
