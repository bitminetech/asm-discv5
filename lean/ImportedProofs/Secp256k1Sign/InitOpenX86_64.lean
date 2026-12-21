import ImportedProofs.Secp256k1Sign.InitBlocksX86_64
import ImportedProofs.Secp256k1Sign.RecordEntryX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

set_option maxHeartbeats 8000000
set_option maxRecDepth 36000

def arguments : List Instr :=
  [move .rbx .rdi,move .r12 .rsi,⟨.lea .q .rbp (fromReg .rsp 64),5⟩,move .rdi .rbp,
   ⟨.mov .d (.reg .rsi) (.imm 2096),5⟩]

theorem prepare_shape : prepare = callerEnter 2168 7 ++ arguments := by rfl

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 36
  stack : t.regs.get .rsp = s.regs.get .rsp - 2216
  memory : t.mem = pushedMemory s 6
  config : t.regs.get .rbx = s.regs.get .rdi
  output : t.regs.get .r12 = s.regs.get .rsi
  scratch : t.regs.get .rbp = t.regs.get .rsp + 64
  dst : t.regs.get .rdi = t.regs.get .rbp
  len : t.regs.get .rsi = 2096
  live : t.ms = none
  direction : t.flags.df = s.flags.df

theorem open_frame (s : Cpu) (live : s.ms = none) : Opened s (execute prepare s) := by
  rw [prepare_shape,execute_append,caller_enter_execution _ _ _ live]
  let f := enteredCaller s 2168 7
  have entered := entered_caller_state s 2168 7
  have pc : f.rip = s.rip + 17#64 := entered.2.1
  have stack : f.regs.get .rsp = s.regs.get .rsp - 2216#64 := by
    change (enteredCaller s 2168 7).regs.get .rsp = _
    rw [entered.2.2.1,Regs.get_set_same,callerStack,BitVec.sub_sub]
    rfl
  have same (reg : GPR) (other : reg ≠ .rsp) : f.regs.get reg = s.regs.get reg := by
    change (enteredCaller s 2168 7).regs.get reg = _
    rw [entered.2.2.1,Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have mem : f.mem = pushedMemory s 6 := entered.2.2.2
  have ok : f.ms = none := entered.1.trans live
  change Opened s (execute arguments f)
  simp only [arguments,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rbx .rdi ok,move_effect _ .r12 .rsi (by exact ok),
    step_lea .q .rbp _ (by exact ok) rfl,move_effect _ .rdi .rbp (by exact ok),
    step_mov_reg_imm .d .rsi 2096 (by exact ok)]
  have df : f.flags.df = s.flags.df := by rfl
  constructor <;> simp (config := {decide := true})
    [ok,df,pc,stack,same,mem,Ea.offset,fromReg,
      Value.writeView,Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc,
      BitVec.sub_eq_add_neg]

end Discv5.Init.X86_64
