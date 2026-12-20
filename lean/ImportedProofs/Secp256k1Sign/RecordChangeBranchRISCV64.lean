import ImportedProofs.Secp256k1Sign.RecordChangeCodeRISCV64
import ImportedProofs.Secp256k1Sign.RecordBranchRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary projectAt expectedAt)

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def checkStatus (built : Bool) : Instruction :=
  ⟨.branch .ne 10 0 (if built then 10 else 38),2⟩

theorem status_decoded (built : Bool) :
    ((sites.drop (if built then 43 else 37)).take 1).map projectAt =
      [expectedAt (if built then 118 else 100, ordinary (checkStatus built))] := by
  cases built <;> rfl

theorem status_effect (s : CPU) (built : Bool) (base : Addr)
    (pc : s.pc = base + (if built then 118 else 100)) :
    (checkStatus built).step s =
      {s with pc := base + if s.reg 10#5 = 0#64 then (if built then 120 else 102)
        else (if built then 128 else 138)} := by
  cases built <;> by_cases h : s.reg 10#5 = 0#64 <;>
    simp [checkStatus,Instruction.step,Branch.taken,CPU.advance,pc,show s.reg 0#5 = 0#64 from rfl,h,BitVec.add_assoc]

end Discv5.RecordChange.RISCV64
