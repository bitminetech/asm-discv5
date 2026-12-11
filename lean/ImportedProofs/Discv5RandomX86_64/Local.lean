import ImportedProofs.Discv5RandomX86_64.Image
import ImportedProofs.Discv5ReseedX86_64.Restore

namespace Discv5.Random.X86_64
open X86
open Discv5.Reseed.X86_64
  (save allocate move header load store adr ret restoreInstructions locals savedMemory
   save_step allocate_step move_step header_step load_step store_step)

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
attribute [local irreducible] Mem.readSize Mem.writeSize

def prologue : List Instr :=
  [save .rbx 1, save .rbp 1, save .r12 2, save .r13 2, save .r14 2, save .r15 2,
   allocate, move .rbx .rdi, move .rbp .rsi, move .r12 .rdx]

def testCount : Instr := ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩
def branchZero : Instr := ⟨.jcc .e 136, 6⟩
def advanceCounter : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
def writeCounter : Instr := ⟨.mov .q (.mem (adr .rbx 144)) (.reg .rax), 7⟩
def digestPointer : Instr := ⟨.lea .q .rsi (adr .rsp 64), 5⟩

def stageArgs : List Instr :=
  [header 0 64 8, header 8 24 9, header 16 40 9,
   load .rbx 112 4, store 24, load .rbx 120 4, store 32,
   load .rbx 128 7, store 40, load .rbx 136 7, store 48,
   load .rbx 144 7, store 56, advanceCounter, writeCounter,
   move .rdi .rsp, digestPointer]

def clamp : List Instr :=
  [⟨.mov .d (.reg .rcx) (.imm 32), 5⟩, ⟨.bin .cmp .q (.reg .r12) (.reg .rcx), 3⟩,
   ⟨.cmov .b .q .rcx (.reg .r12), 4⟩, ⟨.bin .sub .q (.reg .r12) (.reg .rcx), 3⟩,
   move .rdi .rbp, digestPointer]

def transfer : Instr := ⟨.repstrop .rep .movs .b, 2⟩

def back : List Instr := [move .rbp .rdi, ⟨.jmp (.rel (-145#64)), 5⟩]

theorem prologue_decode :
    (offsets.take 10).map (decode archive) = prologue.map some := by decide +kernel

theorem test_decode :
    ((offsets.drop 10).take 2).map (decode archive) = [some testCount, some branchZero] := by
  decide +kernel

theorem stage_decode :
    ((offsets.drop 12).take 17).map (decode archive) = stageArgs.map some := by decide +kernel

theorem clamp_decode :
    ((offsets.drop 30).take 6).map (decode archive) = clamp.map some := by decide +kernel

theorem transfer_decode : decode archive 158 = some transfer := rfl

theorem back_decode :
    ((offsets.drop 37).take 2).map (decode archive) = back.map some := by decide +kernel

theorem restore_decode :
    (offsets.drop 39).map (decode archive) = restoreInstructions.map some := by decide +kernel

def run (instructions : List Instr) (s : Cpu) : Cpu :=
  instructions.foldl (fun state instruction => X86.step instruction state) s

theorem prologue_result (s : Cpu) (live : s.ms = none) :
    let prepared := run prologue s
    prepared.ms = none ∧ prepared.rip = s.rip + 23#64 ∧
    prepared.regs.get .rsp = locals s ∧ prepared.regs.get .rbx = s.regs.get .rdi ∧
    prepared.regs.get .rbp = s.regs.get .rsi ∧ prepared.regs.get .r12 = s.regs.get .rdx ∧
    prepared.mem = savedMemory s := by
  simp [run, prologue, save_step, allocate_step, move_step, live, locals, savedMemory,
    BitVec.add_assoc, BitVec.sub_eq_add_neg, Regs.get_set_ne]

def tested (s : Cpu) : Cpu :=
  {s with rip := s.rip + 3#64
          flags := Flags.logic .q (s.regs.get .r12) (s.oracle.bits s.oracle.cursor) s.flags
          oracle := {s.oracle with cursor := s.oracle.cursor + 1}}

theorem tested_step (s : Cpu) (live : s.ms = none) :
    X86.step testCount s = tested s := by
  simp [tested, testCount, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  rfl

def testResult (s : Cpu) : Cpu := run [testCount, branchZero] s

theorem test_result (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 145#64) = true) :
    testResult s = {tested s with rip := s.rip + (if s.regs.get .r12 = 0 then 145 else 9)} := by
  simp only [testResult, run, List.foldl_cons, List.foldl_nil, tested_step s live]
  simp [tested, branchZero, X86.step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked,
    target, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, BitVec.add_assoc]
  split <;> simp_all

theorem back_result (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip - 137#64) = true) :
    run back s = {s with regs := s.regs.set .rbp (s.regs.get .rdi), rip := s.rip - 137#64} := by
  simp only [run, back, List.foldl_cons, List.foldl_nil, move_step s live]
  have addr : s.rip + 3#64 + 5#64 + 18446744073709551471#64 = s.rip - 137#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  simp [X86.step, Cpu.stopped, live, Cpu.setRipChecked, addr, target]

end Discv5.Random.X86_64
