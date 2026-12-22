import ImportedProofs.Secp256k1Sign.StepVisitCostX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

theorem cursorData_append (xs ys : List Instr) (s : Cpu) :
    cursorData (xs ++ ys) s = cursorData xs s ++ cursorData ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append,cursorData,ih,cursorData,List.cons_append]
    rfl

set_option linter.unusedSimpArgs false

theorem scratch_data (s : Cpu) :
    cursorData scratchTest s = [some [⟨false,s.regs.r13,8⟩],some []] := by
  simp [scratchTest,cursorData,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get]

theorem next_data (s : Cpu) (live : s.ms = none) :
    cursorData nextCode s = [some [⟨false,position s,8⟩],some [⟨false,s.regs.rsp+8,8⟩,⟨true,s.regs.rsp+8,8⟩],some []] := by
  simp only [nextCode,cursorData,advance_effect _ live]
  simp [advance,advanced,increment,position,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,Regs.set]

theorem range_data (s : Cpu) (live : s.ms = none) :
    cursorData rangeCode s = [some [⟨false,s.regs.r12 + 8,8⟩],some [],some [⟨false,s.regs.r12 + 16,8⟩],some [],some [⟨true,s.regs.rsp,8⟩],some [⟨true,s.regs.rsp + 8,8⟩]] := by
  simp only [rangeCode,cursorData]
  rw [step_mov_reg_mem .q .r15 _ live rfl,step_add_reg_reg .q .r15 .r12 (by exact live),
    step_mov_reg_mem .q .rax _ (by exact live) rfl,step_add_reg_reg .q .rax .r15 (by exact live),
    step_mov_mem_reg .q _ .rax (by exact live) rfl]
  simp [advance,advanced,increment,position,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,Regs.set]

theorem capacity_data (s : Cpu) (live : s.ms = none) :
    cursorData headerCode s = [some [],some [⟨false,s.regs.r14,8⟩],some [],some []] := by
  simp only [headerCode,cursorData]
  rw [step_mov_reg_imm _ _ _ live]
  simp [advance,advanced,increment,position,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,Regs.set]

end Discv5.Step.X86_64
