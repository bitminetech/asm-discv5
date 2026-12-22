import ImportedProofs.Secp256k1Sign.WhoPacketX86_64
import ImportedProofs.Secp256k1Sign.WhoSequenceX86_64


namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

open private store_imm from ImportedProofs.Secp256k1Sign.WhoDrawX86_64

def attachArgs : List Instr :=
  [⟨.lea .q .rax (fromReg .r12 200),8⟩,
   ⟨.mov .q (.mem (fromReg .rax 16)) (.imm 0),8⟩,
   ⟨.mov .q (.mem (fromReg .rax 0)) (.imm 324),7⟩,
   ⟨.mov .q (.mem (fromReg .rax 8)) (.imm 24),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r15 224)),7⟩]

theorem attach_decoded (l : LinkLayout) :
    (block l (.test .attach)).take 5 = attachArgs := rfl

theorem prepare_attach (s : Cpu) (ok : s.ms = none) :
    let t := execute attachArgs s
    t.rip = s.rip + 38 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = (((s.mem.writeSize .q (s.regs.get .r12 + 216) 0).writeSize .q (s.regs.get .r12 + 200) 324).writeSize .q (s.regs.get .r12 + 208) 24) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rax = t.mem.readSize .q (s.regs.get .r15 + 224) := by
  simp only [attachArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rax _ ok rfl,
    store_imm _ _ 0 _ (by exact ok) rfl,
    store_imm _ _ 324 _ (by exact ok) rfl,
    store_imm _ _ 24 _ (by exact ok) rfl,
    step_mov_reg_mem .q .rax _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

end Discv5.OnWhoareyou.X86_64
