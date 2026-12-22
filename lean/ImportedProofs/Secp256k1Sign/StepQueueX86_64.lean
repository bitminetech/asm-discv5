import ImportedProofs.Secp256k1Sign.DatagramClearX86_64
import ImportedProofs.Secp256k1Sign.StepQueueData
import ImportedProofs.Secp256k1Sign.StepQueueCodeX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Zero.ARM64 (Within)

open Discv5.OnDatagram.X86_64 (store_imm)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)

structure Queued (base : Word) (s t : Cpu) : Prop where
  pc : t.rip = base+610
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  memory : byteView t.mem = queueMemory (byteView s.mem) s.regs.r14
  regs : t.regs = s.regs.set .r15 (start s)

theorem queue_effect (s : Cpu) (base : Word) (pc : s.rip = base+586) (ok : s.ms = none)
    (apart : ∀ j < 8, ¬Within (s.regs.r14+8) 16 (s.regs.r12+8+BitVec.ofNat 64 j)) :
    Queued base s (execute queueCode s) := by
  simp only [queueCode,rangeCode,List.take_succ_cons,List.take_zero,List.cons_append,List.nil_append,
    execute,List.foldl_cons,List.foldl_nil]
  rw [store_imm _ _ 24 _ ok rfl,store_imm _ _ 0 _ (by exact ok) rfl,
    step_mov_reg_mem .q .r15 _ (by exact ok) rfl,step_add_reg_reg .q .r15 .r12 (by exact ok)]
  constructor
  · simp [pc,BitVec.add_assoc]
  · exact ok
  · rfl
  · simp [Ea.offset,Ea.addr,fromReg,Regs.get,byteView_write64,queueMemory]
  · have saved := queue_event (byteView s.mem) _ _ apart
    simp [start,Ea.addr,Ea.offset,fromReg,Regs.get,Regs.set,Cpu.getReg,Value.writeView_q,
      Value.trunc_q,Flags.addResult,byteView_read64,byteView_write64]
    rw [queueMemory] at saved
    exact saved

end Discv5.Step.X86_64
