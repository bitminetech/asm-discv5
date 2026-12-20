import ImportedProofs.Secp256k1Sign.RecordChangeAssetsX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeResidencyX86_64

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

open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}



variable {u z v : Cpu} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

def SignedRun (s w : Cpu) (x : Input) (req : Request) (a : NestedBuild l base (Change.next x req.writes))
    (capacity used : Nat) (e : a.Environment) (tick : Nat)
    (y : Cpu) (tr : Report) (xs : List AccessEvent) :=
  Rejoined (req := req) s.rip (afterSetter req.endpoint w) a
    (stateAt (byteView s.mem) (rootPtr s))
    (window a.cpu.mem.read (a.cpu.regs.r12)) capacity used e tick y tr xs

theorem AtBuild.installed {exec : Address → Prop} {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (first : Installed exec s.rip s)
    (code : covers live s.rip bytes.length) :
    Installed exec s.rip (execute RecordBuild.X86_64.leave y) := by
  apply Rejoined.installed run h.reach.dock
  exact first.retained h.site.loaded code

theorem AtBuild.pair (one : AtBuild s t w x req a live keep)
    (two : AtBuild u z v x req b more also) (eq : SameCall s u)
    (ea : a.Environment) (eb : b.Environment)
    (ta tb : Nat) (space : 328 ≤ capacity - 24 - used)
    (release : Release x req a.key b.key) :
    plan x req a.key = plan x req b.key ∧
    ∃ y y' tr xs ys,
      SignedRun s w x req a capacity used ea ta y tr xs ∧
      SignedRun u v x req b capacity used eb tb y' tr ys := by
  let first := one
  let second := two
  let t' := afterSetter req.endpoint w
  let v' := afterSetter req.endpoint v
  have root : t'.regs.rbp = v'.regs.rbp :=
    first.reach.root.trans (eq.root.trans second.reach.root.symm)
  have stack : t'.regs.rsp = v'.regs.rsp := by
    rw [first.reach.stack,second.reach.stack,eq.stack]
  have dock : Dock s.rip v' b.cpu := by rw [eq.pc]; exact second.reach.dock
  obtain ⟨path,y,z,tr,xs,ys,one,two⟩ :=
    signing_pair a b ea eb ta tb
      first.reach.data.room space first.journal second.journal
      first.reach.dock dock root stack (release first.reach.data.room)
  refine ⟨path,y,z,tr,xs,ys,one,?_⟩
  unfold SignedRun
  rw (occs := .pos [1]) [← eq.pc]
  exact two

end Discv5.RecordChange.X86_64
