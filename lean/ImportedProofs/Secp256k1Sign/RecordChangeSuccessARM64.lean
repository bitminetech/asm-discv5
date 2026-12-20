import ImportedProofs.Secp256k1Sign.RecordChangeRecover
import ImportedProofs.Secp256k1Sign.RecordChangeBranchARM64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustARM64
import ImportedProofs.Secp256k1Sign.RecordChangePairARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
attribute [local irreducible] runDecoded

def toEmit (s : State) := runDecoded [branch .emit] (runDecoded [mov .x0 .x28] s)

theorem enter_emit (s : State) (base : Address) (pc : s.pc = base + 144) :
    let t := toEmit s
    t.pc = base - BitVec.ofNat 64 (distance .emit) ∧ t.readReg64 .lr = base + 152 ∧
    t.readReg64 .x0 = s.readReg64 .x28 ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem := by
  have move : runDecoded [mov .x0 .x28] s =
      (s.writeReg64 .x0 (s.readReg64 .x28)).advancePC := move_effect s 0 28
  have atSite : (runDecoded [mov .x0 .x28] s).pc = base + BitVec.ofNat 64 (site .emit) := by
    rw [move]
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  rw [toEmit,call_effect .emit base _ atSite,move]
  simp [State.setPC,State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    pc,BitVec.add_assoc]

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {capacity used : Nat} {s : State} {base : Address}

theorem successful_build (pc : s.pc = base + 140) (ok : s.readReg64 .x0 = 0#64)
    (h : Resume before saved x req.writes sk capacity used
      (stateAt s.mem (s.readReg64 .x20)) (s.readReg64 .x0)) :
    let t := toEmit (runDecoded [checkStatus true] s)
    t.pc = base - BitVec.ofNat 64 (distance .emit) ∧ t.readReg64 .lr = base + 152 ∧
    t.readReg64 .x0 = s.readReg64 .x28 ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem ∧
    Resume before saved x req.writes sk capacity used (stateAt t.mem (s.readReg64 .x20)) 0 := by
  have jump : runDecoded [checkStatus true] s = s.setPC (base + 144) := by
    rw [status_effect s true base pc,if_pos ok];rfl
  rw [ok] at h
  rw [jump]
  obtain ⟨ip,link,arg,sp,live,mem⟩ := enter_emit (s.setPC (base + 144)) base rfl
  refine ⟨ip,link,arg,sp,live,mem,?_⟩
  rw [mem]
  exact h

end Discv5.RecordChange.ARM64
