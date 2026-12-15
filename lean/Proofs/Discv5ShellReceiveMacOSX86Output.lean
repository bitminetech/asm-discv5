import Proofs.Discv5ShellReceiveMacOSX86Fetch
import X86.Theorems

namespace Discv5.ShellReceive.MacOS.X86_64

open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def writePacketLength : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 48}) (.reg .r14), 5⟩
def roundingInput : Instr := ⟨.lea .q .rax {base := some .r14, disp := 63}, 4⟩
def roundEvent : Instr := ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩
def writeEventSize : Instr := ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩
def writeDatagramKind : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 1), 9⟩
def addressPayloadEnd : Instr := ⟨.lea .q .rdi {base := some .r12, index := some .r14, disp := 56}, 5⟩
def addressEventEnd : Instr := ⟨.lea .q .rcx {base := some .r12, index := some .rax}, 4⟩
def calculatePadding : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
def clearPaddingByte : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def packetInstructions : List Instr :=
  [writePacketLength, roundingInput, roundEvent, writeEventSize, writeDatagramKind,
    addressPayloadEnd, addressEventEnd, calculatePadding, clearPaddingByte]

def packetState (u : Cpu) : Nat → Cpu
  | 0 => u
  | n + 1 => step packetInstructions[n]! (packetState u n)

def rounded (length : Val) : Val := (length + 63) &&& (-8)
def nativePaddingCount (length : Val) : Val := rounded length - (length + 56)

def packetMemory (m : Mem) (out length : Val) : Mem :=
  ((m.writeSize .q (out + 48) length).writeSize .q out (rounded length)).writeSize .q (out + 8) 1

def idleSize : Instr := ⟨.mov .q (.mem {base := some .r12}) (.imm 24), 8⟩
def idleKind : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 8), 9⟩
def idleError : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .r13), 5⟩

def idleSized (u : Cpu) : Cpu := step idleSize u
def idleKinded (u : Cpu) : Cpu := step idleKind (idleSized u)
def idleWritten (u : Cpu) : Cpu := step idleError (idleKinded u)

def idleMemory (m : Mem) (out errno : Val) : Mem :=
  ((m.writeSize .q out 24).writeSize .q (out + 8) 8).writeSize .q (out + 16) errno

def paddingInstruction : Instr := ⟨.repstrop .rep .stos .b, 2⟩

theorem event_output_decode :
    ((linkedSites.drop 163).take 10).map Prod.snd = packetInstructions ++ [paddingInstruction] ∧
    ((linkedSites.drop 176).take 3).map Prod.snd = [idleSize, idleKind, idleError] := by decide +kernel

private theorem cancel_packet_base (a b c : Val) : a+b-(a+c) = b-c := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    a + b + (-a + -c) = (a + -a) + (b + -c) := by ac_rfl
    _ = b + -c := by rw [BitVec.add_comm a (-a), BitVec.add_left_neg, BitVec.zero_add]

theorem packet_layout {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨163, by decide⟩)
    (live : u.ms = none) :
    ∀ n (fit : n ≤ 9),
      let v := packetState u n
      let out := u.regs.r12
      let length := u.regs.r14
      let lenMemory := u.mem.writeSize .q (out + 48) length
      let sizeMemory := lenMemory.writeSize .q out (rounded length)
      v.rip = pcAt s.rip ⟨163+n, by change 163+n < 197; omega⟩ ∧ v.ms = none ∧
      v.mem = (if n = 0 then u.mem else if n < 4 then lenMemory
        else if n < 5 then sizeMemory else packetMemory u.mem out length) ∧
      v.regs = {u.regs with
        rax := if n = 9 then 0 else if n ≤ 1 then u.regs.rax else if n = 2 then length + 63 else rounded length
        rdi := if 6 ≤ n then out + (length + 56) else u.regs.rdi
        rcx := if n < 7 then u.regs.rcx else if n = 7 then out + rounded length else nativePaddingCount length} ∧
      v.flags.df = u.flags.df := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa [packetState, live] using pc
  | succ n ih =>
    intro fit
    obtain ⟨op, ol, om, og, oflag⟩ := ih (by omega)
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [packetState, packetInstructions, writePacketLength, roundingInput, roundEvent, writeEventSize,
        writeDatagramKind, addressPayloadEnd, addressEventEnd, calculatePadding, clearPaddingByte,
        step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Regs.get, Regs.set,
        Value.writeView, Value.trunc, Ea.addr, Ea.offset, live, pc, pcAt, offset, linkedInstructionOffsets, linkedSites, BitVec.add_assoc,
        Flags.logic, Flags.sub, Flags.subResult, Flags.fromResult, rounded, packetMemory, nativePaddingCount,
        op, ol, om, og, oflag, Size.mask, full, Scale.toVal, cancel_packet_base]

theorem packet_setup_instruction (n : Nat) (fit : n < 9) :
    instruction ⟨163+n, by change 163+n < 197; omega⟩ = packetInstructions[n]! := by
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option linter.unusedSimpArgs false in
theorem idle_prefix (u : Cpu) (live : u.ms = none) :
    idleSized u = {u with mem := u.mem.writeSize .q u.regs.r12 24, rip := u.rip + 8} ∧
    idleKinded u = {u with
      mem := (idleSized u).mem.writeSize .q (u.regs.r12 + 8) 8
      rip := u.rip + 17} := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have a : idleSized u = {u with mem := u.mem.writeSize .q u.regs.r12 24, rip := u.rip + 8} := by
    simp [idleSized, idleSize, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, full]
  have b : idleKinded u = {u with
      mem := (idleSized u).mem.writeSize .q (u.regs.r12 + 8) 8
      rip := u.rip + 17} := by
    simp [idleKinded, idleKind, a, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask,
      full, BitVec.add_assoc]
  exact ⟨a, b⟩

theorem idle_step (u : Cpu) (live : u.ms = none) :
    idleWritten u = {u with mem := idleMemory u.mem u.regs.r12 u.regs.r13, rip := u.rip + 22} := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  obtain ⟨a, b⟩ := idle_prefix u live
  unfold idleWritten idleError
  rw [step_mov_mem_reg .q _ .r13 (by simpa [b]) rfl]
  simp [idleMemory, a, b, Ea.addr, Ea.offset, Regs.get, Cpu.getReg, Value.trunc, Size.mask,
    full, BitVec.add_assoc]

end Discv5.ShellReceive.MacOS.X86_64
