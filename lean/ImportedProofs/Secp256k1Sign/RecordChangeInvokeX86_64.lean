import ImportedProofs.Secp256k1Sign.RecordChangeReachX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeMountX86_64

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

variable {t u v : Cpu} {sk other : Vector UInt8 32}

def Reached.invoke {g : ChangeGrant l base}
    (reach : Reached s t g.cpu x req sk) (ip : s.rip - BitVec.ofNat 64 (distance .build) = base) :
    NestedBuild l base (Change.next x req.writes) :=
  mount g (reach.dock.pc.trans ip) reach.data

theorem Reached.journal {g : ChangeGrant l base}
    (reach : Reached s t g.cpu x req sk) (ip : s.rip - BitVec.ofNat 64 (distance .build) = base) :
    Journal (req := req) (reach.invoke ip) (stateAt (byteView s.mem) (rootPtr s))
      (window g.cpu.mem.read (g.cpu.regs.r12)) :=
  mount_journal g (reach.dock.pc.trans ip) reach.data

theorem reached_pair {g h : ChangeGrant l base}
    (first : Reached s t g.cpu x req sk) (second : Reached u v h.cpu x req other)
    (eq : SameCall s u) (ip : s.rip - BitVec.ofNat 64 (distance .build) = base)
    (ea : (first.invoke ip).Environment)
    (eb : (second.invoke (eq.pc ▸ ip)).Environment)
    (ta tb : Nat) (space : 328 ≤ capacity - 24 - used)
    (release : Release x req sk other) :
    plan x req sk = plan x req other ∧
    ∃ y z tr xs ys,
      Rejoined (req := req) s.rip t (first.invoke ip)
        (stateAt (byteView s.mem) (rootPtr s)) (window g.cpu.mem.read (g.cpu.regs.r12))
        capacity used ea ta y tr xs ∧
      Rejoined (req := req) u.rip v (second.invoke (eq.pc ▸ ip))
        (stateAt (byteView u.mem) (rootPtr u)) (window h.cpu.mem.read (h.cpu.regs.r12))
        capacity used eb tb z tr ys := by
  have root : t.regs.rbp = v.regs.rbp :=
    first.root.trans (eq.root.trans second.root.symm)
  have stack : t.regs.rsp = v.regs.rsp := by
    rw [first.stack,second.stack,eq.stack]
  have dock : Dock s.rip v h.cpu := by rw [eq.pc]; exact second.dock
  obtain ⟨path,y,z,tr,xs,ys,a,b⟩ :=
    signing_pair (first.invoke ip) (second.invoke (eq.pc ▸ ip)) ea eb ta tb
      first.data.room space (first.journal ip) (second.journal (eq.pc ▸ ip))
      first.dock dock root stack (release first.data.room)
  refine ⟨path,y,z,tr,xs,ys,a,?_⟩
  rw (occs := .pos [1]) [← eq.pc]
  exact b

end Discv5.RecordChange.X86_64
