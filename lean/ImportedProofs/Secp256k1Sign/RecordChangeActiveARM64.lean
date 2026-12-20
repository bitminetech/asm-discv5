import ImportedProofs.Secp256k1Sign.RecordChangeAssetsARM64

import ImportedProofs.Secp256k1Sign.RecordChangeResidencyARM64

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

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

def SignedRun (s w : State) (x : Input) (req : Request) (a : NestedBuild l base (Change.next x req.writes))
    (capacity used : Nat) (e : a.Environment) (tick : Nat)
    (y : State) (tr : Report) (xs : List AccessEvent) :=
  Rejoined (req := req) s.pc (afterSetter req.endpoint w) a
    (stateAt s.mem (rootPtr s))
    (window a.cpu.mem.read8 (a.cpu.readReg64 .x21)) capacity used e tick y tr xs

theorem AtBuild.installed {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (first : Installed s.pc s)
    (code : covers live s.pc bytes.length) :
    Installed s.pc (runDecoded RecordBuild.ARM64.leave y) := by
  apply Rejoined.installed run h.reach.dock
  exact first.retained h.site.permission h.site.loaded code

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
  have root : t'.readReg64 .x20 = v'.readReg64 .x20 :=
    first.reach.root.trans (eq.root.trans second.reach.root.symm)
  have stack : t'.sp = v'.sp := by
    rw [first.reach.stack,second.reach.stack,eq.stack]
  have dock : Dock s.pc v' b.cpu := by rw [eq.pc]; exact second.reach.dock
  obtain ⟨path,y,z,tr,xs,ys,one,two⟩ :=
    signing_pair a b ea eb ta tb
      first.reach.data.room space first.journal second.journal
      first.reach.dock dock root stack (release first.reach.data.room)
  refine ⟨path,y,z,tr,xs,ys,one,?_⟩
  unfold SignedRun
  rw (occs := .pos [1]) [← eq.pc]
  exact two

end Discv5.RecordChange.ARM64
