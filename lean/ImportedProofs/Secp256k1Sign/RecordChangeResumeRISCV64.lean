import ImportedProofs.Secp256k1Sign.RecordChangeInvariant
import ImportedProofs.Secp256k1Sign.RecordChangeRejoinRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeSuccessRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeUndoRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

theorem Rejoined.branch {a : NestedBuild l layout p (Change.next x req.writes)} {e : a.Environment}
    {tick v out tr}
    (h : Rejoined (req := req) parent s a before saved capacity used e tick v out tr)
    (ordered : Ordered x) (valid : req.Valid) (room : full x req.writes = false) :
    let q := (RecordBuild.RISCV64.exitState v)
    (route x req a.key = .published ∧
      let t := toEmit parent ((checkStatus true).step q)
      t.pc = parent + RecordChange.RISCV64.relative .emit ∧ t.reg 1 = parent + 126 ∧
      t.reg 10 = q.reg 26 ∧ t.reg 2 = q.reg 2 ∧ t.mem = q.mem ∧
      Resume before saved x req.writes a.key capacity used (stateAt t.mem (q.reg 18)) 0) ∨
    (route x req a.key = .failed ∧
      let t := unbuild q
      t.pc = parent + 138 ∧ t.reg 2 = q.reg 2 ∧ t.reg 18 = q.reg 18 ∧ t.reg 19 = q.reg 19 ∧
      Rejection x req a.key before saved (stateAt t.mem (t.reg 18))) := by
  rcases Resume.branch (req := req) h.resumed ordered valid room h.status with ⟨done,ok⟩ | ⟨failed,bad⟩
  · exact .inl ⟨done,successful_build (req := req) h.pc ok h.resumed⟩
  · exact .inr ⟨failed,failed_build (req := req) h.pc bad h.resumed⟩

end Discv5.RecordChange.RISCV64
