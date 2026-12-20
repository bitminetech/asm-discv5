import ImportedProofs.Secp256k1Sign.RecordChangeRecover
import ImportedProofs.Secp256k1Sign.RecordChangeBranchRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangePairRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeCallRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64 (execute Invocation statePtr)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] execute

def toEmit (base : Addr) (s : CPU) :=
  entryState .emit base ((⟨.add 10 0 26,2⟩ : Instruction).step s)

theorem enter_emit (s : CPU) (base : Addr) (pc : s.pc = base + 120) :
    let t := toEmit base s
    t.pc = base + relative .emit ∧ t.reg 1 = base + 126 ∧
    t.reg 10 = s.reg 26 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [toEmit,entryState,Instruction.step,CPU.reg,CPU.put,
    CPU.advance,pc,BitVec.add_assoc]

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {capacity used : Nat} {s : CPU} {base : Addr}

theorem successful_build (pc : s.pc = base + 118) (ok : s.reg 10#5 = 0#64)
    (h : Resume before saved x req.writes sk capacity used (stateAt s.mem (s.reg 18)) (s.reg 10#5)) :
    let t := toEmit base ((checkStatus true).step s)
    t.pc = base + relative .emit ∧ t.reg 1 = base + 126 ∧
    t.reg 10 = s.reg 26 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧
    Resume before saved x req.writes sk capacity used (stateAt t.mem (s.reg 18)) 0 := by
  let q := {s with pc := base + 120}
  have jump : (checkStatus true).step s = q := by
    rw [status_effect s true base pc,if_pos ok];rfl
  rw [ok] at h
  rw [jump]
  obtain ⟨ip,link,arg,sp,mem⟩ := enter_emit q base rfl
  refine ⟨ip,link,arg,sp,mem,?_⟩
  rw [mem]
  exact h

end Discv5.RecordChange.RISCV64
