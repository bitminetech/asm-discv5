import ImportedProofs.Secp256k1Sign.WhoBlocksX86_64
import ImportedProofs.Secp256k1Sign.RecordEntryX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

set_option maxHeartbeats 8000000
set_option maxRecDepth 36000

def arguments : List Instr :=
  [move .r15 .rdi,⟨.lea .q .rsi (fromReg .r15 152),7⟩]

def prepare := callerEnter 8 4 ++ arguments

theorem open_decoded (l : LinkLayout) : block l (.args .findRequest) = prepare := rfl

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 24
  stack : t.regs.get .rsp = s.regs.get .rsp - 56
  memory : t.mem = pushedMemory s 6
  scratch : t.regs.get .r15 = s.regs.get .rdi
  context : t.regs.get .rdi = s.regs.get .rdi
  needle : t.regs.get .rsi = s.regs.get .rdi + 152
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
  rw [move_effect _ .r15 .rdi ok,step_lea .q .rsi _ (by exact ok) rfl]
  have df : f.flags.df = s.flags.df := by rfl
  constructor <;> simp (config := {decide := true})
    [ok,df,pc,stack,same,mem,Ea.offset,fromReg,
      Value.writeView,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc,
      BitVec.sub_eq_add_neg]

end Discv5.OnWhoareyou.X86_64
