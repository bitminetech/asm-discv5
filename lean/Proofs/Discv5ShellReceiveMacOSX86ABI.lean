import Proofs.Discv5ShellReceiveMacOSX86ReceiveArgs
import Proofs.Discv5ShellReceiveMacOSX86LocalCalls
import Proofs.Discv5BucketX86_64Prologue

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.Bucket.X86_64 (push_effect read_write_word)

def intelFrame : Val := 216

def saveOrder : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def firstBlock : List Instr :=
  saveOrder.map (fun reg => ⟨.push .q (.reg reg), if reg = .rbp ∨ reg = .rbx then 1 else 2⟩) ++
  [⟨.bin .sub .q (.reg .rsp) (.imm intelFrame), 7⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩]

theorem first_block_decodes :
    (linkedSites.take 10).map Prod.snd = firstBlock := by
  decide +kernel

def savePrefix (s : Cpu) (count : Nat) : Cpu :=
  (saveOrder.take count).foldl (fun t reg => t.push .q (t.getReg .q reg false)) s

theorem save_prefix_sp (s : Cpu) :
    (savePrefix s 6).regs.rsp = s.regs.rsp - 48 := by
  simp [savePrefix, saveOrder, Cpu.push, Cpu.setReg, Regs.set, Regs.get,
    Value.writeView, BitVec.sub_sub]

def prologue (s : Cpu) : Cpu :=
  let saved := savePrefix s 6
  {saved with
    rip := s.rip + 26
    regs := {saved.regs with
      rsp := s.regs.rsp - 264
      rbx := s.regs.rdi
      rbp := s.regs.rsi
      r12 := s.regs.rdx}
    flags := Flags.sub .q saved.regs.rsp intelFrame saved.flags}

set_option maxRecDepth 4000 in
theorem prologue_exec (s : Cpu) (live : s.ms = none) :
    firstBlock.foldl (fun t ins => step ins t) s = prologue s := by
  have mask (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
  simp [firstBlock, saveOrder, savePrefix, prologue, intelFrame,
    step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.push, Cpu.setReg,
    Cpu.setRip, Cpu.writeMem, Regs.set, Regs.get, Value.writeView, mask,
    wellFormed2, Operand.isMem, Cpu.setFlags, Flags.subResult,
    BitVec.sub_sub, BitVec.add_assoc, BitVec.reduceAdd]

theorem prologue_call_alignment (s : Cpu) (sysvEntry : s.regs.rsp.toNat % 16 = 8) :
    (prologue s).regs.rsp.toNat % 16 = 0 := by
  change (s.regs.rsp - 264#64).toNat % 16 = 0
  rw [BitVec.sub_eq_add_neg, BitVec.toNat_add]
  have d : 16 ∣ 2^64 := by decide
  rw [Nat.mod_mod_of_dvd _ d, Nat.add_mod, sysvEntry]
  decide

theorem named_clock_frame (s : Cpu) :
    (prologue s).regs.rsp - 8 = s.regs.rsp - 272 := by
  change s.regs.rsp - 264 - 8 = _
  rw [BitVec.sub_sub]
  rfl

end Discv5.ShellReceive.MacOS.X86_64
