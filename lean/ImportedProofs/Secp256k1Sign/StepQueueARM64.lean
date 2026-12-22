import ImportedProofs.Secp256k1Sign.StepQueueData
import ImportedProofs.Secp256k1Sign.StepQueueCodeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Zero.ARM64 (Within)

open private put_word from ImportedProofs.Secp256k1Sign.StepClockStoreARM64

structure QueueAccess (s : State) : Prop where
  offset : s.mem.canWrite (s.readReg64 (.gpr 23)+8) 8 = true
  count : (s.mem.write64 (s.readReg64 (.gpr 23)+8) 24).canWrite (s.readReg64 (.gpr 23)+16) 8 = true
  events : (queueMemory s.mem (s.readReg64 (.gpr 23))).canRead (s.readReg64 .x21+8) 8 = true
  apart : ∀ j < 8, ¬Within (s.readReg64 (.gpr 23)+8) 16 (s.readReg64 .x21+8+BitVec.ofNat 64 j)

structure Queued (base : Word) (s t : State) : Prop where
  pc : t.pc = base+560
  live : t.status = s.status
  stack : t.sp = s.sp
  memory : t.mem = queueMemory s.mem (s.readReg64 (.gpr 23))
  cursor : t.readReg64 (.gpr 24) = start s
  args : ∀ r : BitVec 5, 19 ≤ r.toNat → r ≠ 24#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

attribute [local irreducible] Memory.write64 Memory.read64 runDecoded

theorem queue_effect (s : State) (base : Word) (pc : s.pc = base+540) (ok : QueueAccess s) :
    Queued base s (runDecoded queueCode s) := by
  let a := (s.writeReg64 .x9 24).advancePC
  let b := (a.setMem (a.mem.write64 (a.readReg64 (.gpr 23)+8) 24)).advancePC
  let c := (b.setMem (b.mem.write64 (b.readReg64 (.gpr 23)+16) 0)).advancePC
  have one : runDecoded [.str .X64 .x9 (.Offset (.gpr 23) 8)] a = b :=
    put_word a .x9 23 8 ok.offset
  have two : runDecoded [.str .X64 .xzr (.Offset (.gpr 23) 16)] b = c :=
    put_word b .xzr 23 16 ok.count
  have load : runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x21 8)] c =
      (c.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x21 + 8))).advancePC := by
    rw [← queue_event _ _ _ ok.apart]
    exact read_word c 9 21 8 (by decide) ok.events
  simp only [queueCode,rangeCode,List.take_succ_cons,List.take_zero,List.cons_append,List.nil_append]
  have init : runDecoded [.moveWide .W64 .MOVZ .x9 24 0] s = a := move_imm s .x9 24
  rw [run_cons,init,run_cons,one,run_cons,two,run_cons,load,plus]
  refine ⟨?_,rfl,rfl,?_,?_,fun r hr ne => ?_⟩
  · simp [c,b,a,State.advancePC,State.writeReg64,State.setMem,pc,BitVec.add_assoc]
  · simp [c,b,a,State.advancePC,State.writeReg64,State.setMem,State.readReg64,queueMemory,RegFile.read,RegFile.write]
  · rfl
  · have h9 : r ≠ 9#5 := by bv_omega
    simp [c,b,a,State.advancePC,State.writeReg64,State.setMem,State.readReg64,RegFile.read,RegFile.write,h9,ne]

end Discv5.Step.ARM64
