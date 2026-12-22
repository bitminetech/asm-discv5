import ImportedProofs.Secp256k1Sign.WhoDrawX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

open private store_imm from ImportedProofs.Secp256k1Sign.WhoDrawX86_64

private theorem put_marker (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .b (.mem (fromReg .rbx 124)) (.imm 2),4⟩ s =
      {s with rip := s.rip + 4, mem := s.mem.writeSize .b (s.regs.get .rbx + 124) 2} := by
  simp [step,live,Cpu.readOperand,Cpu.writeOperand,Cpu.stopped,wellFormed2,Operand.isMem,Cpu.writeMem,Cpu.setRip,
    Ea.addr,Ea.offset,fromReg,Value.trunc,Size.mask]

def copyRecordArgs : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem (fromReg .rbp 184)),7⟩,
   ⟨.mov .q (.mem (fromReg .r12 216)) (.reg .rdx),8⟩,
   ⟨.lea .q .rdi (fromReg .r12 224),8⟩,
   ⟨.lea .q .rsi (fromReg .rbp 192),7⟩]

theorem copy_record_decoded (l : LinkLayout) :
    block l (.args .copyRecord) = copyRecordArgs := rfl

theorem prepare_copy_record (s : Cpu) (ok : s.ms = none) :
    let t := execute copyRecordArgs s
    t.rip = s.rip + 30 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = (s.mem.writeSize .q (s.regs.get .r12 + 216) (s.mem.readSize .q (s.regs.get .rbp + 184))) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rdi = s.regs.get .r12 + 224 ∧
    t.regs.get .rsi = s.regs.get .rbp + 192 ∧
    t.regs.get .rdx = s.mem.readSize .q (s.regs.get .rbp + 184) := by
  simp only [copyRecordArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rdx _ ok rfl,
    step_mov_mem_reg .q _ .rdx (by exact ok) rfl,
    step_lea .q .rdi _ (by exact ok) rfl,
    step_lea .q .rsi _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Cpu.getReg,Value.writeView_q,
    Value.trunc_q,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def encodeArgs : List Instr :=
  [⟨.lea .q .rax (fromReg .r15 6776),7⟩,
   ⟨.mov .q (.mem (fromReg .rax 16)) (.imm 0),8⟩,
   ⟨.mov .q (.mem (fromReg .rax 0)) (.imm 1304),7⟩,
   ⟨.mov .q (.mem (fromReg .rax 8)) (.imm 24),8⟩,
   move .rdi .r12,
   move .rsi .rbx,
   ⟨.lea .q .rdx (fromReg .r13 72),4⟩,
   ⟨.lea .q .rcx (fromReg .r15 5472),7⟩,
   ⟨.lea .q .r8 (fromReg .r15 6776),7⟩]

theorem encode_decoded (l : LinkLayout) :
    block l (.args .encode) = encodeArgs := rfl

theorem prepare_encode (s : Cpu) (ok : s.ms = none) :
    let t := execute encodeArgs s
    t.rip = s.rip + 54 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = (((s.mem.writeSize .q (s.regs.get .r15 + 6792) 0).writeSize .q (s.regs.get .r15 + 6776) 1304).writeSize .q (s.regs.get .r15 + 6784) 24) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rdi = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .rbx ∧
    t.regs.get .rdx = s.regs.get .r13 + 72 ∧
    t.regs.get .rcx = s.regs.get .r15 + 5472 ∧
    t.regs.get .r8 = s.regs.get .r15 + 6776 := by
  simp only [encodeArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rax _ ok rfl,
    store_imm _ _ 0 _ (by exact ok) rfl,
    store_imm _ _ 1304 _ (by exact ok) rfl,
    store_imm _ _ 24 _ (by exact ok) rfl,
    move_effect _ .rdi .r12 (by exact ok),
    move_effect _ .rsi .rbx (by exact ok),
    step_lea .q .rdx _ (by exact ok) rfl,
    step_lea .q .rcx _ (by exact ok) rfl,
    step_lea .q .r8 _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Value.writeView,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def resendArgs : List Instr :=
  [⟨.mov .b (.mem (fromReg .rbx 124)) (.imm 2),4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r15 24)),4⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 1000),6⟩,
   ⟨.mov .q (.mem (fromReg .rbx 128)) (.reg .rax),7⟩,
   move .rdi .r15,
   move .rsi .rbx]

theorem resend_decoded (l : LinkLayout) :
    block l (.args .resend) = resendArgs := rfl

theorem prepare_resend (s : Cpu) (ok : s.ms = none) :
    let t := execute resendArgs s
    t.rip = s.rip + 27 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = ((s.mem.writeSize .b (s.regs.get .rbx + 124) 2).writeSize .q (s.regs.get .rbx + 128) ((s.mem.writeSize .b (s.regs.get .rbx + 124) 2).readSize .q (s.regs.get .r15 + 24) + 1000)) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rdi = s.regs.get .r15 ∧
    t.regs.get .rsi = s.regs.get .rbx := by
  simp only [resendArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [put_marker _ ok,
    step_mov_reg_mem .q .rax _ (by exact ok) rfl,
    step_add_reg_op .q .rax false (.imm 1000) (by exact ok) rfl,
    step_mov_mem_reg .q _ .rax (by exact ok) rfl,
    move_effect _ .rdi .r15 (by exact ok),
    move_effect _ .rsi .rbx (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Cpu.getReg,Cpu.readOperand,Flags.addResult,Flags.add,Flags.fromResult,Value.writeView_q,
    Value.trunc_q,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

end Discv5.OnWhoareyou.X86_64
