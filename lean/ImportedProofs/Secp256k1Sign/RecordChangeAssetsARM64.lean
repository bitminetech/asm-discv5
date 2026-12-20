import ImportedProofs.Secp256k1Sign.RecordChangePreparedCallARM64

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


open Crypto.Baseline (BorrowScope)


/-- Static text, constant pools, stack, and authority for any register file
    matching the loader layout. No assumption about updated table contents,
    sequence, signature, or termination is needed here. -/
structure BuildAssets (l : LinkLayout) (base : Address)
    (s : State) (live keep : Address → Prop) (scope : BorrowScope) : Prop where
  address : s.pc - BitVec.ofNat 64 (distance .build) = base
  reserve : ∀ u, BuildSite s u live →
    ∃ g : ChangeGrant l base, g.cpu = u ∧ g.scope = scope
  protectedFrame : ∀ u, BuildSite s u live →
    ∀ q, keep q → scope.protected q ∧ ¬footprint (statePtr u) (workPtr u) q

structure AtBuild (s t w : State) (x : Input) (req : Request)
    (a : NestedBuild l base (Change.next x req.writes))
    (live keep : Address → Prop) : Prop where
  prepared : PreparedCall s t w x req a.key live keep
  cpu : a.cpu = signingCall (afterSetter req.endpoint w)
  reach : Reached s (afterSetter req.endpoint w) a.cpu x req a.key
  site : BuildSite s a.cpu live
  stable : Retained keep t.mem.read8 a.cpu.mem.read8
  held : ∀ q, keep q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q
  journal : Journal (req := req) a (stateAt s.mem (rootPtr s))
    (window a.cpu.mem.read8 (a.cpu.readReg64 .x21))

theorem PreparedCall.at_build {scope : BorrowScope}
    (h : PreparedCall s t w x req sk live keep)
    (assets : BuildAssets l base s live keep scope) :
    ∃ a : NestedBuild l base (Change.next x req.writes), a.key = sk ∧ a.scope = scope ∧
      AtBuild s t w x req a live keep := by
  obtain ⟨g,cpu,sc⟩ := assets.reserve _ h.site
  have r : Reached s (afterSetter req.endpoint w) g.cpu x req sk := cpu.symm ▸ h.reach
  have site : BuildSite s g.cpu live := cpu.symm ▸ h.site
  refine ⟨r.invoke (g := g) assets.address,rfl,sc,h,cpu,r,site,?_,?_,r.journal (g := g) assets.address⟩
  · change Retained keep t.mem.read8 g.cpu.mem.read8
    rw [cpu];exact h.stable
  · intro q hq
    have held := assets.protectedFrame g.cpu site q hq
    rw [← sc] at held
    exact held

end Discv5.RecordChange.ARM64
