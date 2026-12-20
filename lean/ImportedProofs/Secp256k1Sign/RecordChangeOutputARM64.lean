import ImportedProofs.Secp256k1Sign.RecordChangeUnwindARM64
import ImportedProofs.Secp256k1Sign.RecordChangeContext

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

variable {buffer : Address}

structure AtEmit (initial t : State) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (saved : StateBytes) (buffer : Address) (capacity used : Nat) : Prop where
  ip : t.pc = initial.pc - BitVec.ofNat 64 (distance .emit)
  link : t.readReg64 .lr = initial.pc + 152
  arg : t.readReg64 .x0 = initial.readReg64 .x0
  stack : t.sp = initial.sp - 96
  live : t.status = .Running
  header : Change.Header t.mem.read64 (t.readReg64 .x0) (rootPtr initial) buffer capacity used
  resume : Resume (stateAt initial.mem (rootPtr initial)) saved x req.writes sk capacity used
    (stateAt t.mem (rootPtr initial)) 0

theorem Rejoined.at_emit {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (reach : Reached initial s a.cpu x req a.key)
    (h : Rejoined (req := req) initial.pc s a (stateAt initial.mem (rootPtr initial))
      (window a.cpu.mem.read8 (a.cpu.readReg64 .x21)) capacity used e tick v tr xs)
    (ordered : Ordered x) (valid : req.Valid) (ok : route x req a.key = .published)
    (ctx : Change.Context keep (initial.readReg64 .x0) buffer)
    (header : Change.Header initial.mem.read64 (initial.readReg64 .x0) (rootPtr initial) buffer capacity used)
    (prior : Retained keep initial.mem.read8 a.cpu.mem.read8)
    (held : ∀ q, keep q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q) :
    let q := runDecoded RecordBuild.ARM64.leave v
    let t := toEmit (runDecoded [checkStatus true] q)
    AtEmit initial t x req a.key (window a.cpu.mem.read8 (a.cpu.readReg64 .x21)) buffer capacity used ∧
    Retained keep initial.mem.read8 t.mem.read8 := by
  let q := runDecoded RecordBuild.ARM64.leave v
  let t := toEmit (runDecoded [checkStatus true] q)
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨_,zero⟩ | ⟨bad,_⟩
  case inr => rw [ok] at bad; contradiction
  have root := h.root.trans reach.root
  have top := h.stack.trans reach.stack
  obtain ⟨ip,back,arg,stack,running,memory,post⟩ :=
    successful_build (req := req) h.pc zero h.resumed
  rw [root] at post
  have ready : t.readReg64 .x0 = initial.readReg64 .x0 := arg.trans (h.scratch.trans reach.scratch)
  have frame : Retained keep initial.mem.read8 t.mem.read8 := by
    rw [show t.mem = _ from memory]
    exact prior.trans (build_retains h held)
  refine ⟨⟨ip,back,ready,stack.trans top,running.trans h.platform.1,?_,post⟩,frame⟩
  rw [ready]
  exact header.retain ctx frame

end Discv5.RecordChange.ARM64
