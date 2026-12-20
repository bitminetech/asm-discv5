import ImportedProofs.Secp256k1Sign.RecordChangeReachRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeMountRISCV64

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

variable {t u v : CPU} {sk other : Vector UInt8 32}

def Reached.invoke {g : ChangeGrant l layout p (Change.next x req.writes)}
    (reach : Reached s t g.cpu x req sk) :
    NestedBuild l layout p (Change.next x req.writes) :=
  mount g reach.data

theorem Reached.journal {g : ChangeGrant l layout p (Change.next x req.writes)}
    (reach : Reached s t g.cpu x req sk) :
    Journal (req := req) (reach.invoke) (stateAt s.mem (rootPtr s))
      (window g.cpu.mem.read8 (g.cpu.reg 19)) :=
  mount_journal g reach.data

theorem reached_pair {g h : ChangeGrant l layout p (Change.next x req.writes)}
    (first : Reached s t g.cpu x req sk) (second : Reached u v h.cpu x req other)
    (eq : SameCall s u)
    (ea : (first.invoke).Environment)
    (eb : (second.invoke).Environment)
    (ta tb : Nat) (space : 328 ≤ capacity - 24 - used)
    (release : Release x req sk other) :
    plan x req sk = plan x req other ∧
    ∃ y z out last tr,
      Rejoined (req := req) s.pc t (first.invoke)
        (stateAt s.mem (rootPtr s)) (window g.cpu.mem.read8 (g.cpu.reg 19))
        capacity used ea ta y out tr ∧
      Rejoined (req := req) u.pc v (second.invoke)
        (stateAt u.mem (rootPtr u)) (window h.cpu.mem.read8 (h.cpu.reg 19))
        capacity used eb tb z last tr := by
  have root : t.reg 18 = v.reg 18 :=
    first.root.trans (eq.root.trans second.root.symm)
  have stack : t.reg 2 = v.reg 2 := by
    rw [first.stack,second.stack,frameSP,frameSP,eq.stack]
  have dock : Dock s.pc v h.cpu := by rw [eq.pc]; exact second.dock
  obtain ⟨path,y,z,out,last,tr,a,b⟩ :=
    signing_pair (first.invoke) (second.invoke) ea eb ta tb
      first.data.room space (first.journal) (second.journal)
      first.dock dock root stack (release first.data.room)
  refine ⟨path,y,z,out,last,tr,a,?_⟩
  rw [← eq.pc]
  exact b

end Discv5.RecordChange.RISCV64
