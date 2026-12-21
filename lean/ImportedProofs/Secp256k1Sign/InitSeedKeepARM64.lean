import ImportedProofs.Secp256k1Sign.InitSeedRunARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)
open Discv5.Reseed.ARM64 (keyRegion stackRegion)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {s t : State} {f : Frame} {p : LeafPlan f} {a : Config} {d : Fn} {tr : SeedTrace}
    {label : SeedLabel} {q : Address} {n : Nat}

def atIdentity (s : State) := runDecoded identityArgs (runDecoded timers s)

def OutsideSeed (p : LeafPlan f) (_label : SeedLabel) (s : State) (q : Address) (n : Nat) :=
  ∀ i < n, let b := q + BitVec.ofNat 64 i
           ¬ (keyRegion (invoke p.link f .reseed s)).Contains b ∧
           ¬ (stackRegion (invoke p.link f .reseed s)).Contains b

theorem SeedRun.kept (h : SeedRun p label s t a d tr)
    (away : OutsideSeed p label s q n) :
    ∀ i < n, window t.mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨r,run⟩ := h.call
  intro i hi
  obtain ⟨key,stack⟩ := away i hi
  exact read8_of_cell _ (run.frame _ stack key)

structure SeedSpace (p : LeafPlan f) (label : SeedLabel) (s : State) : Prop where
  config : OutsideStage p f.config 152
  frame : OutsideSeed p label s f.config 152

theorem SeedRun.identity (h : SeedRun p label s t a d tr) (space : SeedSpace p label s)
    (data : Slice s.mem f.config 152 a.byte)
    (access : Access t.mem f.config f.stage) :
    IdentitySite f (atIdentity t) a d ∧ Slice (atIdentity t).mem f.config 152 a.byte := by
  have config : Slice t.mem f.config 152 a.byte :=
    fun i hi => (h.kept space.frame i hi).trans (data i hi)
  obtain ⟨r,run⟩ := h.call
  have site := h.site.identity p.space run config access
  obtain ⟨pos,_⟩ := run.resume h.site.sitePC h.site.dst
  obtain ⟨clock,writes⟩ := pos.clock config access
  obtain ⟨_,same,_⟩ := clock.identity_call
  have prior : LimitInput t.mem f.config f.stage a := ⟨config,space.config.separate⟩
  refine ⟨site,?_⟩
  rw [atIdentity,same,writes]
  exact ((prior.step 152 (by decide) a.now.toBitVec).step 160 (by decide)
    (a.now.toBitVec + 1000)).config

end Discv5.Init.ARM64
