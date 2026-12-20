import ImportedProofs.Secp256k1Sign.RecordChangeReachARM64

import ImportedProofs.Secp256k1Sign.RecordChangeMountARM64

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

variable {t u v : State} {sk other : Vector UInt8 32}

def Reached.invoke {g : ChangeGrant l base}
    (reach : Reached s t g.cpu x req sk) (ip : s.pc - BitVec.ofNat 64 (distance .build) = base) :
    NestedBuild l base (Change.next x req.writes) :=
  mount g (reach.dock.pc.trans ip) reach.data

theorem Reached.journal {g : ChangeGrant l base}
    (reach : Reached s t g.cpu x req sk) (ip : s.pc - BitVec.ofNat 64 (distance .build) = base) :
    Journal (req := req) (reach.invoke ip) (stateAt s.mem (rootPtr s))
      (window g.cpu.mem.read8 (g.cpu.readReg64 .x21)) :=
  mount_journal g (reach.dock.pc.trans ip) reach.data

theorem reached_pair {g h : ChangeGrant l base}
    (first : Reached s t g.cpu x req sk) (second : Reached u v h.cpu x req other)
    (eq : SameCall s u) (ip : s.pc - BitVec.ofNat 64 (distance .build) = base)
    (ea : (first.invoke ip).Environment)
    (eb : (second.invoke (eq.pc ▸ ip)).Environment)
    (ta tb : Nat) (space : 328 ≤ capacity - 24 - used)
    (release : Release x req sk other) :
    plan x req sk = plan x req other ∧
    ∃ y z tr xs ys,
      Rejoined (req := req) s.pc t (first.invoke ip)
        (stateAt s.mem (rootPtr s)) (window g.cpu.mem.read8 (g.cpu.readReg64 .x21))
        capacity used ea ta y tr xs ∧
      Rejoined (req := req) u.pc v (second.invoke (eq.pc ▸ ip))
        (stateAt u.mem (rootPtr u)) (window h.cpu.mem.read8 (h.cpu.readReg64 .x21))
        capacity used eb tb z tr ys := by
  have root : t.readReg64 .x20 = v.readReg64 .x20 :=
    first.root.trans (eq.root.trans second.root.symm)
  have stack : t.sp = v.sp := by
    rw [first.stack,second.stack,eq.stack]
  have dock : Dock s.pc v h.cpu := by rw [eq.pc]; exact second.dock
  obtain ⟨path,y,z,tr,xs,ys,a,b⟩ :=
    signing_pair (first.invoke ip) (second.invoke (eq.pc ▸ ip)) ea eb ta tb
      first.data.room space (first.journal ip) (second.journal (eq.pc ▸ ip))
      first.dock dock root stack (release first.data.room)
  refine ⟨path,y,z,tr,xs,ys,a,?_⟩
  rw (occs := .pos [1]) [← eq.pc]
  exact b

end Discv5.RecordChange.ARM64
