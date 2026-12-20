import ImportedProofs.Secp256k1Sign.RecordChangeActiveRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeDeliveredRISCV64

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

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}



variable {u z v : CPU} {more also : Address → Prop}
    {a b : NestedBuild l layout p (Change.next x req.writes)}

variable {buffer : Address}

structure PublishSite (initial t : CPU) (live : Address → Prop)
    (buffer : Address) (capacity used : Nat) : Prop where
  ip : t.pc = initial.pc + RecordChange.RISCV64.relative .emit
  link : t.reg 1 = initial.pc + 126
  arg : t.reg 10 = initial.reg 10
  stack : t.reg 2 = RecordChange.RISCV64.frameSP initial
  header : Change.Header t.mem.read64 (t.reg 10) (rootPtr initial) buffer capacity used
  loaded : Retained live initial.mem.read8 t.mem.read8

def publishCall (base : Address) (y : CPU) :=
  toEmit base (checked (RecordBuild.RISCV64.exitState y))

theorem AtBuild.output {e : a.Environment} {tick y tr last}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y last tr)
    (ok : route x req a.key = .published)
    (ctx : Change.Context live (s.reg 10) buffer)
    (header : Change.Header s.mem.read64 (s.reg 10) (rootPtr s) buffer capacity used)
    (sub : ∀ q, live q → keep q) :
    let u := publishCall s.pc y
    AtEmit s u x req a.key (window a.cpu.mem.read8 (a.cpu.reg 19)) buffer capacity used ∧
    PublishSite s u live buffer capacity used ∧
    Retained keep t.mem.read8 u.mem.read8 := by
  have call := h.reach
  have ordered := h.prepared.ordered
  have valid := h.prepared.valid
  obtain ⟨atCall,bytes⟩ := Rejoined.at_emit call run ordered valid ok ctx header
    h.site.loaded (fun q hq => h.held q (sub q hq))
  rcases Resume.branch (req := req) (Rejoined.resumed run) ordered valid call.data.room
    (Rejoined.status run) with ⟨_,zero⟩ | ⟨bad,_⟩
  case inr => rw [ok] at bad; contradiction
  obtain ⟨_,_,_,_,mem,_⟩ := successful_build (req := req) (Rejoined.pc run) zero (Rejoined.resumed run)
  refine ⟨atCall,⟨atCall.ip,atCall.link,atCall.arg,atCall.stack,atCall.header,bytes⟩,?_⟩
  · rw [publishCall,checked,mem]
    exact h.stable.trans (build_retains run h.held)

end Discv5.RecordChange.RISCV64
