import ImportedProofs.Secp256k1Sign.InitSeedRunRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)
open Discv5.Reseed.RISCV64 (VirtualState)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {s t : CPU} {f : Frame} {p : LeafPlan f} {a : Config} {d : Fn} {tr : SeedTrace}
    {label : SeedLabel} {q : Address} {n : Nat}

def atIdentity (s : CPU) := evalArgs identityArgs (afterTimers s)

def OutsideSeed (p : LeafPlan f) (_label : SeedLabel) (s : CPU) (q : Address) (n : Nat) :=
  ∀ i < n, let b := q + BitVec.ofNat 64 i
           SeedApart p.layout p.copy (reseedImage p.link) (f.target p.link .reseed)
             (invoke p.link f .reseed s) b

theorem SeedRun.kept (h : SeedRun p label s t a d tr)
    (_off : OutsideStage p q n)
    (away : OutsideSeed p label s q n) :
    ∀ i < n, window t.mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨r,last,run⟩ := h.call
  intro i hi
  have eq := run.outside _ (away i hi)
  rw [invoke_memory] at eq
  exact eq

structure SeedSpace (p : LeafPlan f) (label : SeedLabel) (s : CPU) : Prop where
  config : OutsideStage p f.config 152
  frame : OutsideSeed p label s f.config 152
  stage : ∀ i < 2096, i < 112 ∨ 112 + 32 ≤ i →
    SeedApart p.layout p.copy (reseedImage p.link) (f.target p.link .reseed)
      (invoke p.link f .reseed s) (f.stage + BitVec.ofNat 64 i)

theorem SeedRun.identity (h : SeedRun p label s t a d tr) (space : SeedSpace p label s)
    (data : Slice s.mem f.config 152 a.byte) :
    IdentitySite f (atIdentity t) a d ∧ Slice (atIdentity t).mem f.config 152 a.byte := by
  have config : Slice t.mem f.config 152 a.byte :=
    fun i hi => (h.kept space.config space.frame i hi).trans (data i hi)
  obtain ⟨r,last,run⟩ := h.call
  have site := h.site.identity r.view p.stage space.stage run config
  have mapped (i : Fin 32) : p.layout.observed (f.stage + 112 + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc,show (112 : Addr) = BitVec.ofNat 64 112 from rfl,← BitVec.ofNat_add]
    exact p.stage _ (by have := i.isLt;omega)
  obtain ⟨pos,_⟩ := run.resume h.site.sitePC h.site.dst mapped
  obtain ⟨clock,writes⟩ := pos.clock config
  obtain ⟨_,same,_⟩ := clock.identity_call
  have prior : LimitInput t.mem f.config f.stage a := ⟨config,space.config.separate⟩
  refine ⟨site,?_⟩
  rw [atIdentity,same,writes]
  exact ((prior.step 152 (by decide) a.now.toBitVec).step 160 (by decide)
    (a.now.toBitVec + 1000)).config

end Discv5.Init.RISCV64
