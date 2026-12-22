import ImportedProofs.Secp256k1Sign.WhoDrawX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

def copyLocalArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r15 11016),7⟩,
   ⟨.lea .q .rsi (fromReg .rbp 72),4⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]

theorem copy_local_decoded (l : LinkLayout) :
    block l (.args .copyLocal) = copyLocalArgs := rfl

theorem prepare_copy_local (s : Cpu) (ok : s.ms = none) :
    let t := execute copyLocalArgs s
    t.rip = s.rip + 16 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .rdi = s.regs.get .r15 + 11016 ∧
    t.regs.get .rsi = s.regs.get .rbp + 72 ∧
    t.regs.get .rdx = 32 := by
  simp only [copyLocalArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ ok rfl,
    step_lea .q .rsi _ (by exact ok) rfl,
    step_mov_reg_imm .d .rdx 32 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def copyRemoteArgs : List Instr :=
  [move .rdi .rax,
   move .rsi .rbx,
   ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]

theorem copy_remote_decoded (l : LinkLayout) :
    block l (.args .copyRemote) = copyRemoteArgs := rfl

theorem prepare_copy_remote (s : Cpu) (ok : s.ms = none) :
    let t := execute copyRemoteArgs s
    t.rip = s.rip + 11 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .rdi = s.regs.get .rax ∧
    t.regs.get .rsi = s.regs.get .rbx ∧
    t.regs.get .rdx = 32 := by
  simp only [copyRemoteArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rax ok,
    move_effect _ .rsi .rbx (by exact ok),
    step_mov_reg_imm .d .rdx 32 (by exact ok)]
  simp (config := {decide := true}) [ok,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def deriveArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r15 13096),7⟩,
   ⟨.lea .q .rsi (fromReg .rbx 32),4⟩,
   move .rdx .r14,
   ⟨.lea .q .rcx (fromReg .r15 11016),7⟩,
   ⟨.lea .q .r8 (fromReg .r15 13064),7⟩]

theorem derive_decoded (l : LinkLayout) :
    block l (.args .derive) = deriveArgs := rfl

theorem prepare_derive (s : Cpu) (ok : s.ms = none) :
    let t := execute deriveArgs s
    t.rip = s.rip + 28 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .rdi = s.regs.get .r15 + 13096 ∧
    t.regs.get .rsi = s.regs.get .rbx + 32 ∧
    t.regs.get .rdx = s.regs.get .r14 ∧
    t.regs.get .rcx = s.regs.get .r15 + 11016 ∧
    t.regs.get .r8 = s.regs.get .r15 + 13064 := by
  simp only [deriveArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ ok rfl,
    step_lea .q .rsi _ (by exact ok) rfl,
    move_effect _ .rdx .r14 (by exact ok),
    step_lea .q .rcx _ (by exact ok) rfl,
    step_lea .q .r8 _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def signArgs : List Instr :=
  [⟨.lea .q .r12 (fromReg .r15 1200),7⟩,
   move .rdi .rbp,
   move .rsi .r14,
   ⟨.lea .q .rdx (fromReg .r15 13128),7⟩,
   move .rcx .rbx,
   ⟨.lea .q .r8 (fromReg .r12 96),5⟩]

theorem sign_decoded (l : LinkLayout) :
    block l (.args .sign) = signArgs := rfl

theorem prepare_sign (s : Cpu) (ok : s.ms = none) :
    let t := execute signArgs s
    t.rip = s.rip + 28 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .rdi = s.regs.get .rbp ∧
    t.regs.get .rsi = s.regs.get .r14 ∧
    t.regs.get .rdx = s.regs.get .r15 + 13128 ∧
    t.regs.get .rcx = s.regs.get .rbx ∧
    t.regs.get .r8 = s.regs.get .r15 + 1296 ∧
    t.regs.get .r12 = s.regs.get .r15 + 1200 := by
  simp only [signArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .r12 _ ok rfl,
    move_effect _ .rdi .rbp (by exact ok),
    move_effect _ .rsi .r14 (by exact ok),
    step_lea .q .rdx _ (by exact ok) rfl,
    move_effect _ .rcx .rbx (by exact ok),
    step_lea .q .r8 _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def copyPointArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r12 160),8⟩,
   ⟨.lea .q .rsi (fromReg .r15 13128),7⟩,
   ⟨.mov .d (.reg .rdx) (.imm 33),5⟩]

theorem copy_point_decoded (l : LinkLayout) :
    block l (.args .copyPoint) = copyPointArgs := rfl

theorem prepare_copy_point (s : Cpu) (ok : s.ms = none) :
    let t := execute copyPointArgs s
    t.rip = s.rip + 20 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .r12 + 160 ∧
    t.regs.get .rsi = s.regs.get .r15 + 13128 ∧
    t.regs.get .rdx = 33 := by
  simp only [copyPointArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ ok rfl,
    step_lea .q .rsi _ (by exact ok) rfl,
    step_mov_reg_imm .d .rdx 33 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def installArgs : List Instr :=
  [move .rdi .r15,
   move .rsi .rbx,
   ⟨.lea .q .rdx (fromReg .rbx 72),4⟩,
   ⟨.lea .q .rcx (fromReg .r15 13064),7⟩,
   ⟨.lea .q .r8 (fromReg .rcx 16),4⟩]

theorem install_decoded (l : LinkLayout) :
    block l (.args .install) = installArgs := rfl

theorem prepare_install (s : Cpu) (ok : s.ms = none) :
    let t := execute installArgs s
    t.rip = s.rip + 21 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .r15 ∧
    t.regs.get .rsi = s.regs.get .rbx ∧
    t.regs.get .rdx = s.regs.get .rbx + 72 ∧
    t.regs.get .rcx = s.regs.get .r15 + 13064 ∧
    t.regs.get .r8 = s.regs.get .r15 + 13080 := by
  simp only [installArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .r15 ok,
    move_effect _ .rsi .rbx (by exact ok),
    step_lea .q .rdx _ (by exact ok) rfl,
    step_lea .q .rcx _ (by exact ok) rfl,
    step_lea .q .r8 _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def copyIdArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r12 40),5⟩,
   ⟨.lea .q .rsi (fromReg .rbp 72),4⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]

theorem copy_id_decoded (l : LinkLayout) :
    block l (.args .copyId) = copyIdArgs := rfl

theorem prepare_copy_id (s : Cpu) (ok : s.ms = none) :
    let t := execute copyIdArgs s
    t.rip = s.rip + 14 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .r12 + 40 ∧
    t.regs.get .rsi = s.regs.get .rbp + 72 ∧
    t.regs.get .rdx = 32 := by
  simp only [copyIdArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ ok rfl,
    step_lea .q .rsi _ (by exact ok) rfl,
    step_mov_reg_imm .d .rdx 32 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

end Discv5.OnWhoareyou.X86_64
