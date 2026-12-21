import ImportedProofs.Secp256k1Sign.InitSetterSpaceX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 48000
set_option maxHeartbeats 3900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {s v : Cpu} {a : Config} {d : Fn}
    {q : Address} {n : Nat} {z : TableStates} {ts : TableTrace} {tr : SignTrace}

theorem SignRun.kept (h : SignRun p s v a d tr)
    (link : OffLink f q n)
    (off : ∀ {x} (r : SignLoan p h.site x), BorrowedOutside r.grant.scope r.grant.cpu q n) :
    ∀ i < n, window (afterBuild v).mem.read q i = window s.mem.read q i := by
  obtain ⟨x,r,last,run,_⟩ := h.ran
  let call := h.site.mount p.space r.grant r.cpu r.input
  obtain ⟨_,_,_,_,seen,_⟩ := run.1
  have frame := (seen.guarantees call.loans.resources).2.2.1
  intro i hi
  obtain ⟨prot,apart⟩ := off r i hi
  have keep := Crypto.ARM64.Imported.read8_of_cell _ (frame _ prot apart)
  change window (afterBuild v).mem.read q i = window r.grant.cpu.mem.read q i at keep
  rw [r.cpu] at keep
  exact keep.trans (h.site.sitePC.push_keeps (l := p.link) link i hi)

variable {label : SeedLabel} {u : FrontStates} {xs : FrontTrace}

structure StagedRun (g : TablePlan p) (label : SeedLabel) (s : Cpu) (a : Config) (d : Fn)
    (u : FrontStates) (z : TableStates) (v : Cpu) (xs : FrontTrace) (ts : TableTrace)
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
  rw [h.sign.kept space.table.stage.link (fun r => r.output) i hi,h.table.kept space.table i hi,
    h.front.kept access space.front i hi,resultBytes,access.launch.matchFrame]
  exact access.launch.outside _ (access.isolation.apart i hi)

theorem StagedRun.slots (h : StagedRun g label s a d u z v xs ts tr)
    (access : FrontAccess p label s a) (space : StageSpace g label a u z f.slots savedSize) :
    ∀ i < savedSize, window (afterBuild v).mem.read f.slots i = window (startCPU s).mem.read f.slots i := by
  intro i hi
  rw [h.sign.kept space.table.stage.link (fun r => r.saved) i hi,h.table.kept space.table i hi,
    h.front.kept access space.front i hi]

end Discv5.Init.X86_64
