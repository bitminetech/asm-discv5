import ImportedProofs.Secp256k1Sign.RecordChangeExitRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeResumeRISCV64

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

variable {initial : CPU} {keep : Address → Prop}

variable {t w y z : CPU} {journal : StateBytes}

theorem Rejoined.rollback_path {a : NestedBuild l layout p (Change.next x req.writes)}
    {e : a.Environment} {tick v out tr}
    (reach : Reached initial (afterSetter req.endpoint w) a.cpu x req a.key)
    (h : Rejoined (req := req) initial.pc (afterSetter req.endpoint w) a (stateAt initial.mem (rootPtr initial))
      (window a.cpu.mem.read8 (a.cpu.reg 19)) capacity used e tick v out tr)
    (start : Started initial t w x req a.key)
    (prog : Progress initial.pc req.endpoint t w x req a.key
      (stateAt initial.mem (rootPtr initial)) journal)
    (ordered : Ordered x) (valid : req.Valid)
    (failed : route x req a.key = .failed)
    (failure : Recovery.Failed initial (unbuild (RecordBuild.RISCV64.exitState v)) x req a.key)
    (last : SafeExit initial z) :
    let q := RecordBuild.RISCV64.exitState v
    (journey initial t w q (unbuild q) initial z req.endpoint).Valid
      (Positioned (addresses initial)) req.endpoint (route x req a.key) := by
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨ok,_⟩ | ⟨_,bad⟩
  · rw [failed] at ok; contradiction
  exact start.failed_path failed (h.sign_positions start.1 prog reach.data.room)
    (decrement_position h.pc (h.root.trans reach.root) bad)
    failure last.last

theorem Rejoined.publication_path {a : NestedBuild l layout p (Change.next x req.writes)}
    {e : a.Environment} {tick v out tr}
    (reach : Reached initial (afterSetter req.endpoint w) a.cpu x req a.key)
    (h : Rejoined (req := req) initial.pc (afterSetter req.endpoint w) a (stateAt initial.mem (rootPtr initial))
      (window a.cpu.mem.read8 (a.cpu.reg 19)) capacity used e tick v out tr)
    (start : Started initial t w x req a.key)
    (prog : Progress initial.pc req.endpoint t w x req a.key
      (stateAt initial.mem (rootPtr initial)) journal)
    (ordered : Ordered x) (valid : req.Valid)
    (published : route x req a.key = .published)
    (back : y.pc = initial.pc + 126)
    (last : SafeExit initial (skipRestore y)) :
    let q := RecordBuild.RISCV64.exitState v
    (journey initial t w q initial y (skipRestore y) req.endpoint).Valid
      (Positioned (addresses initial)) req.endpoint (route x req a.key) := by
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨_,ok⟩ | ⟨bad,_⟩
  case inr => rw [published] at bad; contradiction
  exact start.published_path published (h.sign_positions start.1 prog reach.data.room)
    (publish_positions h.pc ok back) last.last

end Discv5.RecordChange.RISCV64
