import ImportedProofs.Secp256k1Sign.RecordChangePreparedCallRISCV64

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


open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (SamePermission)

/-- Static text, constant pools, stack, and authority for any register file
    matching the loader layout. No assumption about updated table contents,
    sequence, signature, or termination is needed here. -/
structure BuildAssets (l : LinkLayout) (layout : TranslatedMemory) (p : Placement) (m : RegisterMachine) (nextInput : Input)
    (s : CPU) (live keep : Address → Prop) (scope : BorrowScope) : Prop where
  reserve : ∀ u n, BuildSite s u live →
    VirtualState layout n u → SystemRegistersAgree m n → RAMFrame p.ordinary m n → SamePermission s u →
    Discv5.Reseed.RISCV64.KeepsEager s.mem u.mem →
    ∃ g : ChangeGrant l layout p nextInput, g.cpu = u ∧ g.entered = n ∧ g.scope = scope
  protectedFrame : ∀ u, BuildSite s u live →
    ∀ q, keep q → scope.protected q ∧ ¬footprint (statePtr u) (workPtr u) q

structure AtBuild (s t w : CPU) (x : Input) (req : Request)
    (a : NestedBuild l layout p (Change.next x req.writes))
    (live keep : Address → Prop) : Prop where
  prepared : PreparedCall s t w x req a.key live keep
  cpu : a.cpu = signingCall s.pc (afterSetter req.endpoint w)
  reach : Reached s (afterSetter req.endpoint w) a.cpu x req a.key
  site : BuildSite s a.cpu live
  stable : Retained keep t.mem.read8 a.cpu.mem.read8
  held : ∀ q, keep q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q
  journal : Journal (req := req) a (stateAt s.mem (rootPtr s))
    (window a.cpu.mem.read8 (a.cpu.reg 19))

theorem PreparedCall.at_build {scope : BorrowScope}
    (h : PreparedCall s t w x req sk live keep)
    (assets : BuildAssets l layout p m (Change.next x req.writes) s live keep scope)
    (view : VirtualState layout n (signingCall s.pc (afterSetter req.endpoint w)))
    (sys : SystemRegistersAgree m n) (ram : RAMFrame p.ordinary m n)
    (rights : SamePermission s (signingCall s.pc (afterSetter req.endpoint w)))
    (eager : Discv5.Reseed.RISCV64.KeepsEager s.mem (signingCall s.pc (afterSetter req.endpoint w)).mem) :
    ∃ a : NestedBuild l layout p (Change.next x req.writes), a.key = sk ∧ a.entered = n ∧ a.scope = scope ∧
      AtBuild s t w x req a live keep := by
  obtain ⟨g,cpu,machine,sc⟩ := assets.reserve _ n h.site view sys ram rights eager
  have r : Reached s (afterSetter req.endpoint w) g.cpu x req sk := cpu.symm ▸ h.reach
  have site : BuildSite s g.cpu live := cpu.symm ▸ h.site
  refine ⟨r.invoke (g := g),rfl,machine,sc,h,cpu,r,site,?_,?_,r.journal (g := g)⟩
  · change Retained keep t.mem.read8 g.cpu.mem.read8
    rw [cpu];exact h.stable
  · intro q hq
    have held := assets.protectedFrame g.cpu site q hq
    rw [← sc] at held
    exact held

end Discv5.RecordChange.RISCV64
