import ImportedProofs.Secp256k1Sign.StepQueueData
import ImportedProofs.Secp256k1Sign.StepQueueCodeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open Zero.ARM64 (Within)

structure Queued (base : Word) (s t : CPU) : Prop where
  pc : t.pc = base+444
  stack : t.reg 2 = s.reg 2
  memory : t.mem = queueMemory s.mem (s.reg 21)
  node : t.reg 9 = s.reg 9
  cursor : t.reg 22 = start s
  args : ∀ r : Reg, 18 ≤ r.toNat → r.toNat ≠ 22 → t.reg r = s.reg r

theorem queue_effect (s : CPU) (base : Word) (pc : s.pc = base+426)
    (apart : ∀ j < 8, ¬Within (s.reg 21+8) 16 (s.reg 19+8+BitVec.ofNat 64 j)) :
    Queued base s (execute (queueCode.map ordinary) s) := by
  change Queued base s (queueCode.foldl (fun u i => i.step u) s)
  simp (config := {decide := true}) [queueCode,rangeCode,Instruction.step,Width.store,Width.load,
    CPU.advance,CPU.reg,CPU.put,CPU.write,pc,BitVec.add_assoc]
  constructor
  · rfl
  · simp [CPU.reg]
  · simp [queueMemory,CPU.reg]
  · simp [CPU.reg]
  · have saved := queue_event s.mem _ _ apart
    rw [queueMemory] at saved
    simp [CPU.reg] at saved
    simp [start,CPU.reg,saved]
  · intro r hr ne
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega

end Discv5.Step.RISCV64
