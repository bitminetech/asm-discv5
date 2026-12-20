import ImportedProofs.Secp256k1Sign.RecordChangeRecover
import ImportedProofs.Secp256k1Sign.RecordChangeBuildARM64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnARM64
import ImportedProofs.Secp256k1Sign.RecordChangeBranchARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {capacity used : Nat} {s : State} {base : Address}


attribute [local irreducible] runDecoded

def unbuild (s : State) :=
  runDecoded (adjust (op false)) (runDecoded [checkStatus true] s)

theorem failed_build (pc : s.pc = base + 140) (bad : s.readReg64 .x0 ≠ 0#64)
    (read : s.mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true)
    (h : Resume before saved x req.writes sk capacity used
      (stateAt s.mem (s.readReg64 .x20)) (s.readReg64 .x0)) :
    let t := unbuild s
    t.pc = base + 168 ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    Rejection x req sk before saved (stateAt t.mem (t.readReg64 .x20)) := by
  have jump : runDecoded [checkStatus true] s = s.setPC (base + 156) := by
    rw [status_effect s true base pc,if_neg bad];rfl
  let q := s.setPC (base + 156)
  have rd : q.mem.canRead (q.readReg64 .x20 + 104) 8 = true := read
  have wr : q.mem.canWrite (q.readReg64 .x20 + 104) 8 = true := write
  obtain ⟨ip,live,stack,_,regs⟩ := adjust_effect false rd wr
  have ptr : (runDecoded (adjust (op false)) (s.setPC (base + 156))).readReg64 .x20 = s.readReg64 .x20 := regs 20 (by decide)
  unfold unbuild
  rw [jump]
  refine ⟨ip.trans ?_,stack,live,ptr,regs 21 (by decide),.build h bad ?_⟩
  · change base + 156 + 12 = _
    rw [BitVec.add_assoc];rfl
  · rw [ptr]
    exact adjust_bytes false rd wr (x.seq+1) (h.1 bad).2.1

def toRestore (s : State) := runDecoded [branch .restore] (runDecoded restoreArgs s)

theorem enter_restore (pc : s.pc = base + 168) :
    let t := toRestore s
    t.pc = base - BitVec.ofNat 64 (distance .restore) ∧ t.readReg64 .lr = base + 184 ∧
    t.readReg64 .x0 = s.readReg64 .x20 + 496 ∧ t.readReg64 .x1 = s.readReg64 .x21 ∧
    t.readReg64 .x2 = 1544 ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem := by
  obtain ⟨ip,live,sp,mem,dst,src,len⟩ := restore_args s
  have siteEq : (runDecoded restoreArgs s).pc = base + BitVec.ofNat 64 (site .restore) := by
    rw [ip,pc,BitVec.add_assoc];rfl
  rw [toRestore,call_effect .restore base _ siteEq]
  refine ⟨rfl,?_,?_,?_,?_,sp,live,mem⟩
  all_goals simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    siteEq,site,BitVec.add_assoc] at dst src len ⊢
  all_goals assumption

end Discv5.RecordChange.ARM64
