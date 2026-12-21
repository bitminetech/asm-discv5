import ImportedProofs.Secp256k1Sign.InitOpenRISCV64
import ImportedProofs.Secp256k1Sign.InitFields

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 28000
set_option maxHeartbeats 1900000

def timers : List Instruction :=
  [⟨.load .double 5 9 72,4⟩,⟨.store .double 5 18 152,4⟩,
    ⟨.addi 5 5 1000,4⟩,⟨.store .double 5 18 160,4⟩]

theorem timers_decoded (l : LinkLayout) (a b : Bool) :
    ((block l a b (.args .identity)).take 4).map
      (fun i => aesInstruction (i.encoding.width,i.instr)) = timers.map (some ∘ ordinary) := by
  cases l <;> rfl

def afterTimers (s : CPU) := timers.foldl (fun t i => i.step t) s

theorem clock_effect (s : CPU) {c : Config} (h : LoadedConfig s.mem (s.reg 9) c) :
    let t := afterTimers s
    t.pc = s.pc + 16 ∧ t.mem = clockStores s.mem (s.reg 18) c ∧
    ∀ r, r ≠ 5 → t.reg r = s.reg r := by
  have now := h.now
  refine ⟨?_,?_,?_⟩
  · change s.pc + 4 + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · rw [clockStores,← now]
    simp (config := {decide := true}) [afterTimers,timers,Instruction.step,
      CPU.advance,CPU.put,CPU.reg,CPU.write,Width.load,Width.store]
  · intro r hr
    have ne : 5 ≠ r.toNat := fun eq => hr (BitVec.eq_of_toNat_eq eq.symm)
    simp [afterTimers,timers,Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,ne]

end Discv5.Init.RISCV64
