import ImportedProofs.Secp256k1Sign.RecordStatusX86_64
import Proofs.X86_64.Memory64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxRecDepth 44000
set_option maxHeartbeats 12000000

def publishArgs : List Instr :=
  [⟨.mov .q (.mem (fromReg .rbx 184)) (.reg .rdx),7⟩,
   ⟨.lea .q .rdi (fromReg .rbx 192),7⟩,move .rsi .r12]

theorem publish_decode (l : LinkLayout) :
    [303,310,317].map (decodeAt l) = publishArgs.map some := by
  cases l <;> decide +kernel

variable {s : Cpu} {base : Val}

theorem publish_args (live : s.ms = none) :
    let t := execute publishArgs s
    t.rip = s.rip + 17 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.flags.df = s.flags.df ∧
    t.mem = s.mem.writeSize .q (s.regs.rbx + 184) s.regs.rdx ∧
    t.regs.rdi = s.regs.rbx + 192 ∧ t.regs.rsi = s.regs.r12 ∧ t.regs.rdx = s.regs.rdx := by
  simp only [publishArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_mem_reg .q _ .rdx live rfl,step_lea .q .rdi _ (by exact live) rfl,
    move_effect _ .rsi .r12 (by exact live)]
  simp [live,Regs.set,Regs.get,Ea.offset,fromReg,Value.writeView,BitVec.add_assoc,Cpu.getReg,Value.trunc_q]

theorem publish_call (l : LinkLayout) (pc : s.rip = base + 303) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (targetOffset l .publish)) = true) :
    execute (publishArgs ++ [branch .publish l]) s = enter .publish l base (execute publishArgs s) := by
  have a := publish_args live
  simp only [execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
  apply enter_effect _ _ _ _ a.2.1 _ target
  rw [a.1,pc]
  simp [BitVec.add_assoc,site]

theorem publish_events (s : Cpu) (l : LinkLayout) (live : s.ms = none) :
    parentTrace (publishArgs ++ [branch .publish l]) s =
      [(s.rip,⟨.mov .q (.mem (fromReg .rbx 184)) (.reg .rdx),7⟩,[⟨true,s.regs.rbx + 184,8⟩]),
       (s.rip+7,⟨.lea .q .rdi (fromReg .rbx 192),7⟩,[]),
       (s.rip+7+7,move .rsi .r12,[]),
       (s.rip+7+7+3,branch .publish l,[⟨true,s.regs.rsp - 8#64,8⟩])] := by
  simp only [publishArgs,List.cons_append,List.nil_append,parentTrace]
  rw [step_mov_mem_reg .q _ .rdx live rfl,step_lea .q .rdi _ (by exact live) rfl,
    move_effect _ .rsi .r12 (by exact live)]
  have addr : (fromReg .rbx 184).addr s (s.rip + 7#64) = s.regs.rbx + 184 := by
    simp [Ea.addr,Ea.offset,fromReg,Regs.get]
  rw [← addr]
  rfl

end Discv5.RecordBuild.X86_64
