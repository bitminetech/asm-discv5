import ImportedProofs.Secp256k1Sign.DatagramEventsX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 56000
set_option maxHeartbeats 6400000

theorem packet_events (s : Cpu) (ok : s.ms = none) :
    parentTrace (packetArgs) s =
      [(s.rip,(packetArgs)[0]'(by decide),[]),
       (s.rip+7,(packetArgs)[1]'(by decide),[⟨false,s.regs.rbx+48,8⟩]),
       (s.rip+7+4,(packetArgs)[2]'(by decide),[⟨true,s.regs.r15+8080+16,8⟩]),
       (s.rip+7+4+4,(packetArgs)[3]'(by decide),[⟨true,s.regs.r15+8080+0,8⟩]),
       (s.rip+7+4+4+8,(packetArgs)[4]'(by decide),[⟨true,s.regs.r15+8080+8,8⟩]),
       (s.rip+7+4+4+8+8,(packetArgs)[5]'(by decide),[]),
       (s.rip+7+4+4+8+8+4,(packetArgs)[6]'(by decide),[]),
       (s.rip+7+4+4+8+8+4+4,(packetArgs)[7]'(by decide),[⟨false,s.regs.rbx+48,8⟩])] := by
  unfold packetArgs
  rw [parentTrace,step_lea .q .rbp _ ok rfl,
    parentTrace,step_mov_reg_mem .q .rax _ (by exact ok) rfl,
    parentTrace,step_mov_mem_reg .q _ .rax (by exact ok) rfl,
    parentTrace,store_imm _ _ 1304 _ (by exact ok) rfl,
    parentTrace,store_imm _ _ 24 _ (by exact ok) rfl,
    parentTrace,step_lea .q .rdi _ (by exact ok) rfl,
    parentTrace,step_lea .q .rsi _ (by exact ok) rfl]
  simp (config := {decide := true}) [parentTrace,Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
    Value.writeView_q,Regs.get,Regs.set,BitVec.add_assoc]

theorem decode_events (s : Cpu) (ok : s.ms = none) :
    parentTrace (decodeArgs) s =
      [(s.rip,(decodeArgs)[0]'(by decide),[]),
       (s.rip+3,(decodeArgs)[1]'(by decide),[⟨false,s.regs.r15+8,8⟩]),
       (s.rip+3+4,(decodeArgs)[2]'(by decide),[]),
       (s.rip+3+4+4,(decodeArgs)[3]'(by decide),[])] := by
  unfold decodeArgs
  rw [parentTrace,move_effect _ .rdi .rbp ok,
    parentTrace,step_mov_reg_mem .q .rsi _ (by exact ok) rfl,
    parentTrace,step_add_reg_op .q .rsi false (.imm 72) (by exact ok) rfl]
  simp (config := {decide := true}) [parentTrace,Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
    Regs.get,Regs.set,move,BitVec.add_assoc]

theorem reset_events (s : Cpu) (ok : s.ms = none) :
    parentTrace (resetArgs) s =
      [(s.rip,(resetArgs)[0]'(by decide),[]),
       (s.rip+7,(resetArgs)[1]'(by decide),[⟨true,s.regs.r15+5472+16,8⟩]),
       (s.rip+7+8,(resetArgs)[2]'(by decide),[⟨true,s.regs.r15+5472+0,8⟩]),
       (s.rip+7+8+7,(resetArgs)[3]'(by decide),[⟨true,s.regs.r15+5472+8,8⟩]),
       (s.rip+7+8+7+8,(resetArgs)[4]'(by decide),[⟨false,s.regs.r15+168,8⟩]),
       (s.rip+7+8+7+8+7,(resetArgs)[5]'(by decide),[])] := by
  unfold resetArgs
  rw [parentTrace,step_lea .q .rax _ ok rfl,
    parentTrace,store_imm _ _ 0 _ (by exact ok) rfl,
    parentTrace,store_imm _ _ 1304 _ (by exact ok) rfl,
    parentTrace,store_imm _ _ 24 _ (by exact ok) rfl,
    parentTrace,step_mov_reg_mem .q .rax _ (by exact ok) rfl]
  simp (config := {decide := true}) [parentTrace,Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
    Value.writeView_q,Regs.get,Regs.set,move,BitVec.add_assoc]

end Discv5.OnDatagram.X86_64
