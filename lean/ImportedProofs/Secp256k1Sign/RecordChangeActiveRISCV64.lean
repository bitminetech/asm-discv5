import ImportedProofs.Secp256k1Sign.RecordChangeAssetsRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeResidencyRISCV64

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

def SignedRun (s w : CPU) (x : Input) (req : Request) (a : NestedBuild l layout p (Change.next x req.writes))
    (capacity used : Nat) (e : a.Environment) (tick : Nat)
    (y : CPU) (out : RegisterMachine) (tr : List Access) :=
  Rejoined (req := req) s.pc (afterSetter req.endpoint w) a
    (stateAt s.mem (rootPtr s))
    (window a.cpu.mem.read8 (a.cpu.reg 19)) capacity used e tick y out tr

theorem AtBuild.installed {e : a.Environment} {tick y out tr}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y out tr)
    (first : Installed s.pc s)
    (code : covers live s.pc image.length)
    (perm : Reseed.RISCV64.SamePermission s a.cpu) :
    Installed s.pc (RecordBuild.RISCV64.exitState y) := by
  apply Rejoined.installed run h.reach.dock
  refine ⟨first.fit,first.aligned,fun j hj => (h.site.loaded _ (code j hj)).trans (first.bytes j hj),?_⟩
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mpr
  intro j hj
  rw [← perm]
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp first.executable _ hj

theorem AtBuild.pair (one : AtBuild s t w x req a live keep)
    (two : AtBuild u z v x req b more also) (eq : SameCall s u)
    (ea : a.Environment) (eb : b.Environment)
    (ta tb : Nat) (space : 328 ≤ capacity - 24 - used)
    (release : Release x req a.key b.key) :
    plan x req a.key = plan x req b.key ∧
    ∃ y y' out last tr,
      SignedRun s w x req a capacity used ea ta y out tr ∧
      SignedRun u v x req b capacity used eb tb y' last tr := by
  let first := one
  let second := two
  let t' := afterSetter req.endpoint w
  let v' := afterSetter req.endpoint v
  have root : t'.reg 18 = v'.reg 18 :=
    first.reach.root.trans (eq.root.trans second.reach.root.symm)
  have stack : t'.reg 2 = v'.reg 2 := by
    rw [first.reach.stack,second.reach.stack,frameSP,frameSP,eq.stack]
  have dock : Dock s.pc v' b.cpu := by rw [eq.pc]; exact second.reach.dock
  obtain ⟨path,y,z,out,last,tr,one,two⟩ :=
    signing_pair a b ea eb ta tb
      first.reach.data.room space first.journal second.journal
      first.reach.dock dock root stack (release first.reach.data.room)
  refine ⟨path,y,z,out,last,tr,one,?_⟩
  unfold SignedRun
  rw [← eq.pc]
  exact two

end Discv5.RecordChange.RISCV64
