import ImportedProofs.Secp256k1Sign.StepHeaderRISCV64
import ImportedProofs.Secp256k1Sign.StepBody

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def headerPath (s : CPU) : List Operation :=
  gateCode.map ordinary ++ if s.reg 23 ≤ s.reg 22 then [] else itemPath (remaining s) (sizeWord s)

theorem classify (s : CPU) (base : Word) (pc : s.pc = base+68)
    {b p n} (pending : Pending s.mem.read8 (s.reg 22) (s.reg 23) b p n) :
    let t := execute (headerPath s) s
    Kept s t ∧ t.reg 10 = 3 ∧ classified base t (head b p n) := by
  let u := execute (gateCode.map ordinary) s
  obtain ⟨ip,err,k⟩ := gate_effect s base pc
  have mem : u.mem = s.mem := k.memory
  have pos : u.reg 22 = s.reg 22 := k.position
  have stop : u.reg 23 = s.reg 23 := k.args 23 (by decide)
  have left : remaining u = remaining s := by rw [remaining,remaining,pos,stop]
  have same : sizeWord u = sizeWord s := k.size
  rw [← pending.inspect (word_view s.mem _ _)]
  unfold headerPath
  rw [run_append]
  by_cases done : s.reg 23 ≤ s.reg 22
  · rw [if_pos done,inspect,if_pos done]
    rw [if_pos done] at ip
    exact ⟨k,err,ip⟩
  rw [if_neg done]
  rw [if_neg done] at ip
  obtain ⟨j,status,result⟩ := item_effect u base ip (by rw [pos,stop]; exact done)
  rw [left,same] at j status result
  rw [mem,pos,stop] at result
  exact ⟨k.trans j,status.trans err,result⟩

end Discv5.Step.RISCV64
