import ImportedProofs.Secp256k1Sign.RecordChangeDecision
import ImportedProofs.Secp256k1Sign.RecordChangeBuildRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeBranchRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (execute)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {s : CPU} {base : Addr}


def afterSetter (endpoint : Bool) (s : CPU) :=
  (checkStatus false).step (if endpoint then (⟨.jump 20,2⟩ : Instruction).step s else s)

theorem choose (endpoint : Bool) (pc : s.pc = base + if endpoint then 80 else 100)
    (d : Decision x req sk before saved source current (s.reg 18) (s.reg 10#5))
    (frame : Same (window s.mem.read8 (s.reg 18)) (window current (s.reg 18))) :
    let t := afterSetter endpoint s
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.reg 19 = s.reg 19 ∧ t.reg 18 = s.reg 18 ∧
    t.reg 26 = s.reg 26 ∧
    ((full x req.writes = false ∧ t.pc = base + 102 ∧ Accepted x req sk before saved source current (t.reg 18)) ∨
     (full x req.writes = true ∧ t.pc = base + 138 ∧ Rejection x req sk before saved (window t.mem.read8 (t.reg 18)))) := by
  let q := {s with pc := base + 100}
  have atCheck : (if endpoint then (⟨.jump 20,2⟩ : Instruction).step s else s) = q := by
    cases endpoint
    · change s = {s with pc := base + 100}
      rw [show base + 100 = s.pc from pc.symm]
    · rw [if_pos rfl,skip,pc,BitVec.add_assoc];rfl
  rw [afterSetter,atCheck,status_effect q false base rfl]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [show q.reg 10#5 = s.reg 10#5 from rfl,d.status]
  cases fullTable : full x req.writes with
  | true => exact .inr ⟨rfl,rfl,(d.reject fullTable).move frame (fun _ _ => rfl)⟩
  | false => exact .inl ⟨rfl,rfl,d.ready fullTable⟩

end Discv5.RecordChange.RISCV64
