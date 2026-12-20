import ImportedProofs.Secp256k1Sign.RecordChangeExitX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeResumeX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

variable {initial : Cpu} {keep : Address → Prop}

variable {t w y z : Cpu} {journal : StateBytes}

theorem Rejoined.rollback_path {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (reach : Reached initial (afterSetter req.endpoint w) a.cpu x req a.key)
    (h : Rejoined (req := req) initial.rip (afterSetter req.endpoint w) a (stateAt (byteView initial.mem) (rootPtr initial))
      (window a.cpu.mem.read (a.cpu.regs.r12)) capacity used e tick v tr xs)
    (start : Started initial t w x req a.key)
    (prog : Progress initial.rip req.endpoint t w x req a.key
      (stateAt (byteView initial.mem) (rootPtr initial)) journal)
    (ordered : Ordered x) (valid : req.Valid)
    (failed : route x req a.key = .failed)
    (target : canonical (initial.rip + 128) = true)
    (failure : Recovery.Failed initial (unbuild (execute RecordBuild.X86_64.leave v)) x req a.key)
    (last : SafeExit initial z) :
    let q := execute RecordBuild.X86_64.leave v
    (journey initial t w q (unbuild q) initial z req.endpoint).Valid
      (Positioned (addresses initial)) req.endpoint (route x req a.key) := by
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨ok,_⟩ | ⟨_,bad⟩
  · rw [failed] at ok; contradiction
  exact start.failed_path failed (h.sign_positions start.1 prog reach.data.room)
    (decrement_position h.pc (h.stack.trans reach.stack) (h.root.trans reach.root) bad h.platform.1 target)
    failure last.last

theorem Rejoined.publication_path {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (reach : Reached initial (afterSetter req.endpoint w) a.cpu x req a.key)
    (h : Rejoined (req := req) initial.rip (afterSetter req.endpoint w) a (stateAt (byteView initial.mem) (rootPtr initial))
      (window a.cpu.mem.read (a.cpu.regs.r12)) capacity used e tick v tr xs)
    (start : Started initial t w x req a.key)
    (prog : Progress initial.rip req.endpoint t w x req a.key
      (stateAt (byteView initial.mem) (rootPtr initial)) journal)
    (ordered : Ordered x) (valid : req.Valid)
    (published : route x req a.key = .published)
    (target : canonical (initial.rip + 128) = true)
    (back : y.rip = initial.rip + 126)
    (stack : y.regs.rsp = initial.regs.rsp - 56) (live : y.ms = none)
    (last : SafeExit initial (skipRestore y)) :
    let q := execute RecordBuild.X86_64.leave v
    (journey initial t w q initial y (skipRestore y) req.endpoint).Valid
      (Positioned (addresses initial)) req.endpoint (route x req a.key) := by
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨_,ok⟩ | ⟨bad,_⟩
  case inr => rw [published] at bad; contradiction
  exact start.published_path published (h.sign_positions start.1 prog reach.data.room)
    (publish_positions h.pc (h.stack.trans reach.stack) ok h.platform.1 target back stack live) last.last

end Discv5.RecordChange.X86_64
