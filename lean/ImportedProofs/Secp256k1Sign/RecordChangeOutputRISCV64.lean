import ImportedProofs.Secp256k1Sign.RecordChangeUnwindRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeContext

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

variable {buffer : Address}

structure AtEmit (initial t : CPU) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (saved : StateBytes) (buffer : Address) (capacity used : Nat) : Prop where
  ip : t.pc = initial.pc + RecordChange.RISCV64.relative .emit
  link : t.reg 1 = initial.pc + 126
  arg : t.reg 10 = initial.reg 10
  stack : t.reg 2 = RecordChange.RISCV64.frameSP initial
  header : Change.Header t.mem.read64 (t.reg 10) (rootPtr initial) buffer capacity used
  resume : Resume (stateAt initial.mem (rootPtr initial)) saved x req.writes sk capacity used
    (stateAt t.mem (rootPtr initial)) 0

theorem Rejoined.at_emit {a : NestedBuild l layout p (Change.next x req.writes)}
    {e : a.Environment} {tick v out tr}
    (reach : Reached initial s a.cpu x req a.key)
    (h : Rejoined (req := req) initial.pc s a (stateAt initial.mem (rootPtr initial))
      (window a.cpu.mem.read8 (a.cpu.reg 19)) capacity used e tick v out tr)
    (ordered : Ordered x) (valid : req.Valid) (ok : route x req a.key = .published)
    (ctx : Change.Context keep (initial.reg 10) buffer)
    (header : Change.Header initial.mem.read64 (initial.reg 10) (rootPtr initial) buffer capacity used)
    (prior : Retained keep initial.mem.read8 a.cpu.mem.read8)
    (held : ∀ q, keep q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q) :
    let q := RecordBuild.RISCV64.exitState v
    let t := toEmit initial.pc ((checkStatus true).step q)
    AtEmit initial t x req a.key (window a.cpu.mem.read8 (a.cpu.reg 19)) buffer capacity used ∧
    Retained keep initial.mem.read8 t.mem.read8 := by
  let q := RecordBuild.RISCV64.exitState v
  let t := toEmit initial.pc ((checkStatus true).step q)
  rcases Resume.branch (req := req) h.resumed ordered valid reach.data.room h.status with ⟨_,zero⟩ | ⟨bad,_⟩
  case inr => rw [ok] at bad; contradiction
  have root := h.root.trans reach.root
  have top := h.stack.trans reach.stack
  obtain ⟨ip,back,arg,stack,memory,post⟩ :=
    successful_build (req := req) h.pc zero h.resumed
  rw [root] at post
  have ready : t.reg 10 = initial.reg 10 := arg.trans (h.scratch.trans reach.scratch)
  have frame : Retained keep initial.mem.read8 t.mem.read8 := by
    rw [show t.mem = _ from memory]
    exact prior.trans (build_retains h held)
  refine ⟨⟨ip,back,ready,stack.trans top,?_,post⟩,frame⟩
  rw [ready]
  exact header.retain ctx frame

end Discv5.RecordChange.RISCV64
