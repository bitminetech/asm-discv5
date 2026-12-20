import ImportedProofs.Secp256k1Sign.RecordChangeRecover
import ImportedProofs.Secp256k1Sign.RecordChangeBuildRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeBranchRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (execute)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {capacity used : Nat} {s : CPU} {base : Addr}


attribute [local irreducible] execute

def unbuild (s : CPU) := execute (adjust false) ((checkStatus true).step s)

theorem failed_build (pc : s.pc = base + 118) (bad : s.reg 10#5 ≠ 0#64)
    (h : Resume before saved x req.writes sk capacity used (stateAt s.mem (s.reg 18)) (s.reg 10)) :
    let t := unbuild s
    t.pc = base + 138 ∧ t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧
    Rejection x req sk before saved (stateAt t.mem (t.reg 18)) := by
  let q := {s with pc := base + 128}
  have jump : (checkStatus true).step s = q := by
    rw [status_effect s true base pc,if_neg bad];rfl
  obtain ⟨ip,_,regs⟩ := adjust_effect false q
  have ptr := regs 18 (by decide)
  unfold unbuild
  rw [jump]
  refine ⟨ip.trans ?_,regs 2 (by decide),ptr,regs 19 (by decide),.build h bad ?_⟩
  · change base + 128 + 10 = _
    rw [BitVec.add_assoc];rfl
  · rw [ptr]
    exact adjust_bytes false q (x.seq+1) (h.1 bad).2.1

def toRestore (base : Addr) (s : CPU) := entryState .restore base (applyArgs restoreArgs s)

theorem enter_restore (pc : s.pc = base + 138) :
    let t := toRestore base s
    t.pc = base + relative .restore ∧ t.reg 1 = base + 152 ∧
    t.reg 10 = s.reg 18 + 496 ∧ t.reg 11 = s.reg 19 ∧ t.reg 12 = 1544 ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  obtain ⟨ip,mem,sp,dst,src,len⟩ := restore_args s
  simp (config := {decide := true}) [toRestore,entryState,CPU.reg,CPU.put,CPU.advance,
    ip,pc,BitVec.add_assoc,mem] at sp dst src len ⊢
  exact ⟨dst,src,len,sp⟩

end Discv5.RecordChange.RISCV64
