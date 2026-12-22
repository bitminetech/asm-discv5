import ImportedProofs.Secp256k1Sign.StepStartX86_64
import ImportedProofs.Secp256k1Sign.StepGuardX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.Poly1305.X86_64 (enteredCaller callerStack entered_caller_state caller_enter_execution move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 34
  stack : t.regs.get .rsp = s.regs.get .rsp - 72
  memory : t.mem = pushedMemory s 6
  node : t.regs.get .rbx = s.regs.get .rdi
  tick : t.regs.get .rbp = s.regs.get .rsi
  events : t.regs.get .r12 = s.regs.get .rdx
  scratch : t.regs.get .r13 = s.regs.get .rcx
  actions : t.regs.get .r14 = s.regs.get .r8
  short : t.regs.get .rax = 1
  live : t.ms = none
  direction : t.flags.df = s.flags.df

theorem open_frame (s : Cpu) (live : s.ms = none) : Opened s (execute prepare s) := by
  rw [prepare,execute_append,caller_enter_execution _ _ _ live]
  let f := enteredCaller s 24 4
  have entered := entered_caller_state s 24 4
  have pc : f.rip = s.rip + 14#64 := entered.2.1
  have stack : f.regs.get .rsp = s.regs.get .rsp - 72#64 := by
    change (enteredCaller s 24 4).regs.get .rsp = _
    rw [entered.2.2.1,Regs.get_set_same,callerStack,BitVec.sub_sub]
    rfl
  have same (reg : GPR) (other : reg ≠ .rsp) : f.regs.get reg = s.regs.get reg := by
    change (enteredCaller s 24 4).regs.get reg = _
    rw [entered.2.2.1,Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have mem : f.mem = pushedMemory s 6 := entered.2.2.2
  have ok : f.ms = none := entered.1.trans live
  change Opened s (execute args f)
  simp only [args,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rbx .rdi ok,move_effect _ .rbp .rsi (by exact ok),
    move_effect _ .r12 .rdx (by exact ok),move_effect _ .r13 .rcx (by exact ok),
    move_effect _ .r14 .r8 (by exact ok),step_mov_reg_imm .d .rax 1 (by exact ok)]
  have df : f.flags.df = s.flags.df := by rfl
  constructor <;> simp (config := {decide := true})
    [ok,df,pc,stack,same,mem,Value.writeView,Value.trunc,Size.mask,Regs.get_set_ne,
      Regs.get_set_same,BitVec.add_assoc,BitVec.sub_eq_add_neg]

def scratchSize (s : Cpu) := s.mem.readSize .q s.regs.r13

theorem scratch_effect (s : Cpu) (base : Val) (pc : s.rip = base+34) (live : s.ms = none)
    (target : canonical (base+710) = true) :
    let t := execute scratchTest s
    t.rip = base + (if scratchSize s < 65536 then 710 else 48) ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ t.flags.df = s.flags.df := by
  let u := {s with rip := s.rip + 8,flags := Flags.sub .q (scratchSize s) 65536 s.flags}
  have cmp : step ⟨.bin .cmp .q (.mem (fromReg .r13 0)) (.imm 65536),8⟩ s = u := by
    simp [step,Cpu.stopped,live,Cpu.readOperand,Value.trunc_q,
      Ea.addr,Ea.offset,fromReg,Regs.get,u,scratchSize,Cpu.setFlags,Cpu.setRip,Cpu.readMem,
      wellFormed2,Operand.locked,Operand.isMem]
  have ip : u.rip + 6 = base + 48 := by
    change s.rip + 8 + 6 = _
    rw [pc]
    simp [BitVec.add_assoc]
  simp only [scratchTest,execute,List.foldl_cons,List.foldl_nil,cmp]
  rw [jump u base 48 662 (scratchSize s) 65536 ip rfl live target (below _ _ _)]
  exact ⟨rfl,rfl,rfl,live,rfl⟩

end Discv5.Step.X86_64
