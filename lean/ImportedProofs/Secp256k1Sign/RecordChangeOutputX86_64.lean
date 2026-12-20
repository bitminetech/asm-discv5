import ImportedProofs.Secp256k1Sign.RecordChangeUnwindX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeContext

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

variable {buffer : Address}

structure AtEmit (initial t : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (saved : StateBytes) (buffer : Address) (capacity used : Nat) : Prop where
  ip : t.rip = initial.rip - BitVec.ofNat 64 (distance .emit)
  link : t.mem.readSize .q t.regs.rsp = initial.rip + 126
  arg : t.regs.rdi = initial.regs.rdi
  stack : t.regs.rsp = initial.regs.rsp - 56 - 8
  live : t.ms = none
  header : Change.Header (byteView t.mem).read64 (t.regs.rdi) (rootPtr initial) buffer capacity used
  resume : Resume (stateAt (byteView initial.mem) (rootPtr initial)) saved x req.writes sk capacity used
    (stateAt (byteView t.mem) (rootPtr initial)) 0

theorem Rejoined.at_emit {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (reach : Reached initial s a.cpu x req a.key)
    (h : Rejoined (req := req) initial.rip s a (stateAt (byteView initial.mem) (rootPtr initial))
      (window a.cpu.mem.read (a.cpu.regs.r12)) capacity used e tick v tr xs)
    (ordered : Ordered x) (valid : req.Valid) (ok : route x req a.key = .published)
    (ctx : Change.Context keep (initial.regs.rdi) buffer)
    (header : Change.Header (byteView initial.mem).read64 (initial.regs.rdi) (rootPtr initial) buffer capacity used)
    (prior : Retained keep initial.mem.read a.cpu.mem.read)
    (held : ∀ q, keep q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q)
    (target : canonical (initial.rip - BitVec.ofNat 64 (distance .emit)) = true)
    (failPC : canonical (initial.rip + 128) = true)
    (apart : ∀ i < 2096, 8 ≤ (rootPtr initial + BitVec.ofNat 64 i - (initial.regs.rsp - 56 - 8)).toNat)
    (push : ∀ q, keep q → 8 ≤ (q - (initial.regs.rsp - 56 - 8)).toNat) :
    let q := execute RecordBuild.X86_64.leave v
    let t := toEmit (step (jumpStatus true) (step checkStatus q))
    AtEmit initial t x req a.key (window a.cpu.mem.read (a.cpu.regs.r12)) buffer capacity used ∧
    Retained keep initial.mem.read t.mem.read := by
  let q := execute RecordBuild.X86_64.leave v
  let t := toEmit (step (jumpStatus true) (step checkStatus q))
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨_,zero⟩ | ⟨bad,_⟩
  case inr => rw [ok] at bad; contradiction
  have root := h.root.trans reach.root
  have top := h.stack.trans reach.stack
  obtain ⟨ip,back,arg,stack,running,memory,post⟩ :=
    successful_build (req := req) h.pc h.platform.1 zero target failPC
      (by rw [root,top];exact apart) h.resumed
  rw [root] at post
  have ready : t.regs.rdi = initial.regs.rdi := arg.trans (h.scratch.trans reach.scratch)
  have frame : Retained keep initial.mem.read t.mem.read := by
    rw [show t.mem = _ from memory]
    refine (prior.trans (build_retains h held)).trans ?_
    intro q hq
    exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ (by rw [top];exact push q hq)
  rw [top] at stack
  refine ⟨⟨ip,back,ready,stack,running,?_,post⟩,frame⟩
  rw [ready]
  exact header.retain ctx frame

end Discv5.RecordChange.X86_64
