import ImportedProofs.Secp256k1Sign.InitSetterSpaceARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 48000
set_option maxHeartbeats 3900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {s v : State} {a : Config} {d : Fn}
    {q : Address} {n : Nat} {z : TableStates} {ts : TableTrace} {tr : SignTrace}

theorem SignRun.kept (h : SignRun p s v a d tr)
    (off : ∀ {x} (r : SignLoan p h.site x), BorrowedOutside r.grant.scope r.grant.cpu q n) :
    ∀ i < n, window (afterBuild v).mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨x,r,last,run,_⟩ := h.ran
  let call := h.site.mount r.grant r.cpu r.input
  obtain ⟨_,_,_,_,seen,_⟩ := run.1
  have frame := (seen.guarantees call.loans.resources).2.2.1
  intro i hi
  obtain ⟨prot,apart⟩ := off r i hi
  have keep := Crypto.ARM64.Imported.read8_of_cell _ (frame _ prot apart)
  change window (afterBuild v).mem.read8 q i = window r.grant.cpu.mem.read8 q i at keep
  rw [r.cpu] at keep
  exact keep

variable {label : SeedLabel} {u : FrontStates} {xs : FrontTrace}

structure StagedRun (g : TablePlan p) (label : SeedLabel) (s : State) (a : Config) (d : Fn)
    (u : FrontStates) (z : TableStates) (v : State) (xs : FrontTrace) (ts : TableTrace)
    (tr : SignTrace) : Prop where
  front : Front p label s a d u xs
  table : Setters g (atIdentity u.seed) a d z ts
  sign : SignRun p (toBuild z.network) v a d tr

structure StageSpace (g : TablePlan p) (label : SeedLabel) (a : Config) (u : FrontStates)
    (z : TableStates) (q : Address) (n : Nat) : Prop where
  front : FrontSpace p label a u q n
  table : SetterSpace g (atIdentity u.seed) z q n

theorem StagedRun.output (h : StagedRun g label s a d u z v xs ts tr)
    (access : FrontAccess p label s a) (space : StageSpace g label a u z f.output stateSize) :
    Untouched f (afterBuild v) (resultBytes s s) := by
  intro i hi
  rw [h.sign.kept (fun r => r.output) i hi,h.table.kept space.table i hi,
    h.front.kept access space.front i hi,resultBytes,access.launch.matchFrame]
  exact access.launch.outside _ (access.isolation.apart i hi)

theorem StagedRun.slots (h : StagedRun g label s a d u z v xs ts tr)
    (access : FrontAccess p label s a) (space : StageSpace g label a u z f.slots savedSize) :
    ∀ i < savedSize, window (afterBuild v).mem.read8 f.slots i = window (startCPU s).mem.read8 f.slots i := by
  intro i hi
  rw [h.sign.kept (fun r => r.saved) i hi,h.table.kept space.table i hi,
    h.front.kept access space.front i hi]

end Discv5.Init.ARM64
