import ImportedProofs.Secp256k1Sign.RecordChangeDecision
import ImportedProofs.Secp256k1Sign.RecordChangeBuildARM64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnARM64
import ImportedProofs.Secp256k1Sign.RecordChangeBranchARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {s : State} {base : Address}


attribute [local irreducible] runDecoded

def afterSetter (endpoint : Bool) (s : State) :=
  runDecoded [checkStatus false] (if endpoint then runDecoded [.b 28] s else s)

theorem choose (endpoint : Bool) (pc : s.pc = base + if endpoint then 88 else 116)
    (d : Decision x req sk before saved source current (s.readReg64 .x20) (s.readReg64 .x0))
    (frame : Same (window s.mem.read8 (s.readReg64 .x20)) (window current (s.readReg64 .x20))) :
    let t := afterSetter endpoint s
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x28 = s.readReg64 .x28 ∧
    ((full x req.writes = false ∧ t.pc = base + 120 ∧ Accepted x req sk before saved source current (t.readReg64 .x20)) ∨
     (full x req.writes = true ∧ t.pc = base + 168 ∧ Rejection x req sk before saved (window t.mem.read8 (t.readReg64 .x20)))) := by
  have atCheck : (if endpoint then runDecoded [.b 28] s else s) = s.setPC (base + 116) := by
    cases endpoint
    · change s = s.setPC (base + 116)
      rw [show base + 116 = s.pc from pc.symm]; rfl
    · rw [if_pos rfl,skip,pc,BitVec.add_assoc];rfl
  rw [afterSetter,atCheck,status_effect _ false base rfl]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  have status : (s.setPC (base + 116)).readReg64 .x0 = s.readReg64 .x0 := rfl
  rw [status,d.status]
  cases fullTable : full x req.writes with
  | true => exact .inr ⟨rfl,rfl,(d.reject fullTable).move frame (fun _ _ => rfl)⟩
  | false => exact .inl ⟨rfl,rfl,d.ready fullTable⟩

end Discv5.RecordChange.ARM64
