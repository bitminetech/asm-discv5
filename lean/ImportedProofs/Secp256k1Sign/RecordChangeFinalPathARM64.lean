import ImportedProofs.Secp256k1Sign.RecordChangeExitARM64
import ImportedProofs.Secp256k1Sign.RecordChangeResumeARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

variable {initial : State} {keep : Address → Prop}

variable {t w y z : State} {journal : StateBytes}

theorem Rejoined.rollback_path {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (reach : Reached initial (afterSetter req.endpoint w) a.cpu x req a.key)
    (h : Rejoined (req := req) initial.pc (afterSetter req.endpoint w) a (stateAt initial.mem (rootPtr initial))
      (window a.cpu.mem.read8 (a.cpu.readReg64 .x21)) capacity used e tick v tr xs)
    (start : Started initial t w x req a.key)
    (prog : Progress initial.pc req.endpoint t w x req a.key
      (stateAt initial.mem (rootPtr initial)) journal)
    (ordered : Ordered x) (valid : req.Valid)
    (failed : route x req a.key = .failed)
    (access : WritableSeq (runDecoded RecordBuild.ARM64.leave v).mem (rootPtr initial))
    (failure : Recovery.Failed initial (unbuild (runDecoded RecordBuild.ARM64.leave v)) x req a.key)
    (last : SafeExit initial z x req a.key) :
    let q := runDecoded RecordBuild.ARM64.leave v
    (journey initial t w q (unbuild q) initial z req.endpoint).Valid
      (Positioned (addresses initial) x req a.key) req.endpoint (route x req a.key) := by
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨ok,_⟩ | ⟨_,bad⟩
  · rw [failed] at ok; contradiction
  exact start.failed_path failed (h.sign_positions start.1 prog reach.data.room)
    (decrement_position h.pc (h.stack.trans reach.stack) (h.root.trans reach.root) bad access)
    failure last.last

theorem Rejoined.publication_path {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (reach : Reached initial (afterSetter req.endpoint w) a.cpu x req a.key)
    (h : Rejoined (req := req) initial.pc (afterSetter req.endpoint w) a (stateAt initial.mem (rootPtr initial))
      (window a.cpu.mem.read8 (a.cpu.readReg64 .x21)) capacity used e tick v tr xs)
    (start : Started initial t w x req a.key)
    (prog : Progress initial.pc req.endpoint t w x req a.key
      (stateAt initial.mem (rootPtr initial)) journal)
    (ordered : Ordered x) (valid : req.Valid)
    (published : route x req a.key = .published)
    (back : y.pc = initial.pc + 152)
    (stack : y.sp = initial.sp - 96)
    (last : SafeExit initial (skipRestore y) x req a.key) :
    let q := runDecoded RecordBuild.ARM64.leave v
    (journey initial t w q initial y (skipRestore y) req.endpoint).Valid
      (Positioned (addresses initial) x req a.key) req.endpoint (route x req a.key) := by
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨_,ok⟩ | ⟨bad,_⟩
  case inr => rw [published] at bad; contradiction
  exact start.published_path published (h.sign_positions start.1 prog reach.data.room)
    (publish_positions h.pc (h.stack.trans reach.stack) ok back stack) last.last

end Discv5.RecordChange.ARM64
