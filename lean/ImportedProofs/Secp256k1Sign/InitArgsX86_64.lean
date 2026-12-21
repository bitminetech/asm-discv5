import ImportedProofs.Secp256k1Sign.InitOpenX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move)

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

structure Ready (s t : Cpu) (size : Val) : Prop where
  pc : t.rip = s.rip + size
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  config : t.regs.get .rbx = s.regs.get .rbx
  stage : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .r12 = s.regs.get .r12

theorem key_args (s : Cpu) (live : s.ms = none) :
    let t := execute keyArgs s
    Ready s t 7 ∧
    t.regs.get .rdi = s.regs.get .rbx ∧
    t.regs.get .rsi = s.regs.get .rbp + 32 := by
  simp only [execute,keyArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rbx live,
    step_lea .q .rsi _ (by exact live) rfl]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc,Ea.offset,fromReg]

theorem copy_args (s : Cpu) (live : s.ms = none) :
    let t := execute copyArgs s
    Ready s t 11 ∧
    t.regs.get .rdi = s.regs.get .rbp ∧
    t.regs.get .rsi = s.regs.get .rbx ∧
    t.regs.get .rdx = 32 := by
  simp only [execute,copyArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rbp live,
    step_mov_reg_reg .q .rsi .rbx (by exact live),
    step_mov_reg_imm .d .rdx _ (by exact live)]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc]

theorem decompress_args (s : Cpu) (live : s.ms = none) :
    let t := execute decompressArgs s
    Ready s t 6 ∧
    t.regs.get .rdi = s.regs.get .rax ∧
    t.regs.get .rsi = s.regs.get .rsp := by
  simp only [execute,decompressArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rax live,
    step_mov_reg_reg .q .rsi .rsp (by exact live)]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc]

theorem hash_args (s : Cpu) (live : s.ms = none) :
    let t := execute hashArgs s
    Ready s t 17 ∧
    t.regs.get .rdi = s.regs.get .rsp ∧
    t.regs.get .rsi = 64 ∧
    t.regs.get .rdx = s.regs.get .rbp + 72 ∧
    t.regs.get .rcx = 1 := by
  simp only [execute,hashArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rsp live,
    step_mov_reg_imm .d .rsi _ (by exact live),
    step_lea .q .rdx _ (by exact live) rfl,
    step_mov_reg_imm .d .rcx _ (by exact live)]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc,Ea.offset,fromReg]

theorem identity_args (s : Cpu) (live : s.ms = none) :
    let t := execute identityArgs s
    Ready s t 22 ∧
    t.regs.get .rdi = s.regs.get .rbp ∧
    t.regs.get .rsi = s.rip - 4192 ∧
    t.regs.get .rdx = 2 ∧
    t.regs.get .rcx = s.rip - 4190 ∧
    t.regs.get .r8 = 2 := by
  simp only [execute,identityArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rbp live,
    step_lea .q .rsi _ (by exact live) rfl,
    step_mov_reg_imm .d .rdx _ (by exact live),
    step_lea .q .rcx _ (by exact live) rfl,
    step_mov_reg_reg .d .r8 .rdx (by exact live)]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc,Ea.offset,fromReg,BitVec.sub_eq_add_neg]

theorem public_args (s : Cpu) (live : s.ms = none) :
    let t := execute publicArgs s
    Ready s t 25 ∧
    t.regs.get .rdi = s.regs.get .rbp ∧
    t.regs.get .rsi = s.rip - 4195 ∧
    t.regs.get .rdx = 9 ∧
    t.regs.get .rcx = s.regs.get .rbp + 32 ∧
    t.regs.get .r8 = 33 := by
  simp only [execute,publicArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rbp live,
    step_lea .q .rsi _ (by exact live) rfl,
    step_mov_reg_imm .d .rdx _ (by exact live),
    step_lea .q .rcx _ (by exact live) rfl,
    step_mov_reg_imm .d .r8 _ (by exact live)]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc,Ea.offset,fromReg,BitVec.sub_eq_add_neg]

theorem endpoint_args (s : Cpu) (live : s.ms = none) :
    let t := execute endpointArgs s
    Ready s t 7 ∧
    t.regs.get .rdi = s.regs.get .rbp ∧
    t.regs.get .rsi = s.regs.get .rbx + 80 := by
  simp only [execute,endpointArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rbp live,
    step_lea .q .rsi _ (by exact live) rfl]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc,Ea.offset,fromReg]

theorem build_args (s : Cpu) (live : s.ms = none) :
    let t := execute buildArgs s
    Ready s t 3 ∧
    t.regs.get .rdi = s.regs.get .rbp := by
  simp only [execute,buildArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rbp live]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q]

theorem publish_args (s : Cpu) (live : s.ms = none) :
    let t := execute publishArgs s
    Ready s t 11 ∧
    t.regs.get .rdi = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .rbp ∧
    t.regs.get .rdx = 2096 := by
  simp only [execute,publishArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .r12 live,
    step_mov_reg_reg .q .rsi .rbp (by exact live),
    step_mov_reg_imm .d .rdx _ (by exact live)]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc]

theorem clear_args (s : Cpu) (live : s.ms = none) :
    let t := execute clearArgs s
    Ready s t 8 ∧
    t.regs.get .rdi = s.regs.get .rax ∧
    t.regs.get .rsi = 243296 := by
  simp only [execute,clearArgs,move,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rax live,
    step_mov_reg_imm .d .rsi _ (by exact live)]
  refine ⟨⟨?_,live,rfl,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView,Value.trunc_q,BitVec.add_assoc]

end Discv5.Init.X86_64
