import ImportedProofs.Discv5OnMessagePacket.X86_64SendRun
import ImportedProofs.Discv5PacketEncode.X86_64Platform

namespace Discv5.SendWhoareyou.X86_64
open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Discv5.Reseed.X86_64 (wrapper_platform)
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

private theorem return_fixed (s : Cpu) (live : s.ms = none) :
    fixedRegs (X86.step ⟨.ret,1⟩ s) = fixedRegs s := by
  cases h : canonical (s.mem.readSize .q s.regs.rsp)
  · simp only [X86.step,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,
      if_false,Op.lockIllegal,Cpu.readMem,Regs.get,h]
    split <;> simp [Cpu.halt,live,fixedRegs,platformState]
  · rw [step_ret_taken live h]; rfl

open Discv5.Copy.X86_64 in
private theorem copy_fixed {op : Instr} (s : Cpu) (live : s.ms = none)
    (member : op ∈ Discv5.Copy.X86_64.instructions) : fixedRegs (X86.step op s) = fixedRegs s := by
  simp only [Discv5.Copy.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · rw [loadCounter,step_mov_reg_reg .q .rcx .rdx live]; rfl
  · by_cases zero : s.regs.rcx = 0#64
    · rw [iterationExit _ live zero]; rfl
    · have applies : repApplies .rep .movs = true := rfl
      simp [copyBytes,X86.step,Cpu.stopped,live,Op.lockIllegal,applies,
        RepPrefix.terminates,Regs.get,Regs.set,Cpu.setReg,Cpu.setRip,Cpu.writeMem,
        stringIter,Value.writeView,Size.bytes,zero,fixedRegs,platformState]
  · rw [setResult,step_mov_reg_reg .q .rax .rdi live]; rfl
  · exact return_fixed _ live

open Discv5.Zero.X86_64 in
private theorem zero_fixed {op : Instr} (s : Cpu) (live : s.ms = none)
    (member : op ∈ Discv5.Zero.X86_64.instructions) : fixedRegs (X86.step op s) = fixedRegs s := by
  simp only [Discv5.Zero.X86_64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · rw [loadCounter,step_mov_reg_reg .q .rcx .rsi live]; rfl
  · rw [clear,step_xor_reg_reg .d .rax .rax live]; rfl
  · by_cases zero : s.regs.rcx = 0#64
    · rw [iterationExit _ live zero]; rfl
    · have applies : repApplies .rep .stos = true := rfl
      simp [zeroBytes,X86.step,Cpu.stopped,live,Op.lockIllegal,applies,
        RepPrefix.terminates,Regs.get,Regs.set,Cpu.setReg,Cpu.setRip,Cpu.writeMem,
        stringIter,Value.writeView,Size.bytes,zero,fixedRegs,platformState]
  · rw [setResult,step_mov_reg_reg .q .rax .rdi live]; rfl
  · exact return_fixed _ live

private theorem ctr_fixed (s : Cpu) (live : s.ms = none) {op : Instr} (known : CtrLocalForm op) :
    fixedRegs (X86.step op s) = fixedRegs s := by
  cases known with
  | scalar leaf => exact scalar_platform_frame op s leaf
  | call displacement shape =>
    subst op
    exact wrapper_platform _ _ live (.inr ⟨displacement,rfl⟩)
  | select shape =>
    subst op
    simp [X86.step,Cpu.stopped,live,fixedRegs,platformState,Cpu.setRip,Cpu.setReg]
  | lastRound shape =>
    subst op
    rw [step_setcc_reg .ne .rdx live]; rfl
  | complement r shape =>
    subst op
    rw [step_not_reg .q r live]; rfl

theorem Decoder.fixed {decoder : Decoder} {s : Cpu} {op : Instr}
    (live : s.ms = none) (known : decoder.known s op)
    (env : Mem) : fixedRegs (X86.step op {s with mem := env}) = fixedRegs s := by
  let u := {s with mem := env}
  cases decoder with
  | caller => exact wrapper_platform op u live known
  | copy => exact copy_fixed u live known
  | mask _ => exact ctr_fixed u live known
  | body _ => exact wrapper_platform op u live known.1
  | zero => exact zero_fixed u live known

theorem NativeRun.fixed {p : Program} {scope : BorrowScope} {env : Environment scope}
    {stop : Val} {tick : Nat} {s t : Cpu} {trace}
    (run : NativeRun p env stop tick s trace t) : fixedRegs t = fixedRegs s := by
  induction run with
  | nil => rfl
  | step live _ _ _ known _ _ _ _ ih => exact ih.trans (Decoder.fixed live known _)

end Discv5.SendWhoareyou.X86_64
