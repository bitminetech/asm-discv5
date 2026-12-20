import ImportedProofs.Secp256k1Sign.RecordChangeCodeX86_64
import ImportedProofs.Secp256k1Sign.RecordEntryX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

set_option maxHeartbeats 8000000
set_option maxRecDepth 36000

def arguments : List Instr :=
  [move .r15 .rdi,move .rbx .rsi,⟨.mov .q (.reg .rbp) (.mem (fromReg .r15 8)),4⟩,
   ⟨.lea .q .r12 (fromReg .r15 11016),7⟩,move .rdi .r12,
   ⟨.lea .q .rsi (fromReg .rbp 496),7⟩,⟨.mov .d (.reg .rdx) (.imm 1544),5⟩]

def prepare := callerEnter 8 4 ++ arguments

theorem open_decoded : ((offsets.take 14).map decodeAt) = prepare.map some := by decide +kernel

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 46
  stack : t.regs.get .rsp = s.regs.get .rsp - 56
  memory : t.mem = pushedMemory s 6
  scratch : t.regs.get .r15 = s.regs.get .rdi
  event : t.regs.get .rbx = s.regs.get .rsi
  state : t.regs.get .rbp = t.mem.readSize .q (s.regs.get .rdi + 8)
  temporary : t.regs.get .r12 = s.regs.get .rdi + 11016
  dst : t.regs.get .rdi = t.regs.get .r12
  src : t.regs.get .rsi = t.regs.get .rbp + 496
  len : t.regs.get .rdx = 1544
  live : t.ms = none
  direction : t.flags.df = s.flags.df

theorem open_frame (s : Cpu) (live : s.ms = none) : Opened s (execute prepare s) := by
  rw [prepare,execute_append,caller_enter_execution _ _ _ live]
  let f := enteredCaller s 8 4
  have entered := entered_caller_state s 8 4
  have pc : f.rip = s.rip + 14#64 := entered.2.1
  have stack : f.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    change (enteredCaller s 8 4).regs.get .rsp = _
    rw [entered.2.2.1,Regs.get_set_same,callerStack,BitVec.sub_sub]
    rfl
  have same (reg : GPR) (other : reg ≠ .rsp) : f.regs.get reg = s.regs.get reg := by
    change (enteredCaller s 8 4).regs.get reg = _
    rw [entered.2.2.1,Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have mem : f.mem = pushedMemory s 6 := entered.2.2.2
  have ok : f.ms = none := entered.1.trans live
  change Opened s (execute arguments f)
  simp only [arguments,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .r15 .rdi ok,move_effect _ .rbx .rsi (by exact ok),
    step_mov_reg_mem .q .rbp _ (by exact ok) rfl,step_lea .q .r12 _ (by exact ok) rfl,
    move_effect _ .rdi .r12 (by exact ok),step_lea .q .rsi _ (by exact ok) rfl,
    step_mov_reg_imm .d .rdx 1544 (by exact ok)]
  have df : f.flags.df = s.flags.df := by rfl
  constructor <;> simp (config := {decide := true})
    [ok,df,pc,stack,same,mem,Ea.offset,Ea.addr,fromReg,
      Value.writeView,Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc,
      BitVec.sub_eq_add_neg]

end Discv5.RecordChange.X86_64
