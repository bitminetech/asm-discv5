import ImportedProofs.Secp256k1Sign.StepClockData
import ImportedProofs.Secp256k1Sign.StepClockRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

structure BeforeReseed (base : Word) (s t : CPU) (time : Word) : Prop where
  pc : t.pc = base+422
  state : t.reg 10 = s.reg 9
  entropy : t.reg 11 = s.reg 18 + 8
  memory : t.mem = clockMemory s.mem (s.reg 9) (s.reg 20) (s.reg 21) time
  stack : t.reg 2 = s.reg 2
  node : t.reg 9 = s.reg 9
  args : ∀ r : Reg, 18 ≤ r.toNat → t.reg r = s.reg r

theorem store_effect (s : CPU) (base : Word) (pc : s.pc = base+400) :
    BeforeReseed base s (execute (clockStores.map ordinary) s) (s.reg 5) := by
  change BeforeReseed base s (clockStores.foldl (fun u i => i.step u) s) _
  simp (config := {decide := true}) [clockStores,Instruction.step,Width.store,CPU.advance,
    CPU.reg,CPU.put,CPU.write,pc,BitVec.add_assoc]
  constructor
  · rfl
  · simp [CPU.reg]
  · simp [CPU.reg]
  · simp [clockMemory,CPU.reg]
  · simp [CPU.reg]
  · simp [CPU.reg]
  · intro r hr
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega

theorem clock_effect (s : CPU) (base : Word) (pc : s.pc = base+386) :
    BeforeReseed base s (execute (timeOps s ++ clockStores.map ordinary) s) (now s) := by
  obtain ⟨ip,val,k⟩ := time_effect s base pc
  have w := store_effect _ base ip
  rw [run_append]
  refine ⟨w.pc,w.state.trans k.node,?_,?_,w.stack.trans k.stack,w.node.trans k.node,
    fun r hr => (w.args r hr).trans (k.args r hr)⟩
  · rw [w.entropy,k.args 18 (by decide)]
  · rw [w.memory,k.memory,k.node,k.args 20 (by decide),k.args 21 (by decide),val]

end Discv5.Step.RISCV64
