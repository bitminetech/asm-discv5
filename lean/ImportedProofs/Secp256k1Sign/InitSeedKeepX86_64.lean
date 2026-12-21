import ImportedProofs.Secp256k1Sign.InitSeedRunX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)
open Discv5.Reseed.X86_64 (keyRegion privateStack)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {s t : Cpu} {f : Frame} {p : LeafPlan f} {a : Config} {d : Fn} {tr : SeedTrace}
    {label : SeedLabel} {q : Address} {n : Nat}

def atIdentity (s : Cpu) := execute identityArgs (execute timers s)

def OutsideSeed (p : LeafPlan f) (_label : SeedLabel) (s : Cpu) (q : Address) (n : Nat) :=
  ∀ i < n, let b := q + BitVec.ofNat 64 i
           ¬ (keyRegion (invoke p.link f .reseed s)).Contains b ∧
           ¬ (privateStack (invoke p.link f .reseed s)).Contains b

theorem SeedRun.kept (h : SeedRun p label s t a d tr)
    (off : OutsideStage p q n)
    (away : OutsideSeed p label s q n) :
    ∀ i < n, window t.mem.read q i = window s.mem.read q i := by
  obtain ⟨r,run⟩ := h.call
  intro i hi
  obtain ⟨key,stack⟩ := away i hi
  exact (run.result.result.frame _ key stack).trans
    (h.site.sitePC.push_keeps (l := p.link) off.link i hi)

structure SeedSpace (p : LeafPlan f) (label : SeedLabel) (s : Cpu) : Prop where
  config : OutsideStage p f.config 152
  frame : OutsideSeed p label s f.config 152

theorem SeedRun.identity (h : SeedRun p label s t a d tr) (space : SeedSpace p label s)
    (data : Slice (byteView s.mem) f.config 152 a.byte) :
    IdentitySite f (atIdentity t) a d ∧ Slice (byteView (atIdentity t).mem) f.config 152 a.byte := by
  have config : Slice (byteView t.mem) f.config 152 a.byte :=
    fun i hi => (h.kept space.config space.frame i hi).trans (data i hi)
  obtain ⟨r,run⟩ := h.call
  have site := h.site.identity p.space run config
  obtain ⟨pos,_⟩ := run.resume h.site.sitePC h.site.dst
  obtain ⟨clock,writes⟩ := pos.clock config
  obtain ⟨_,same,_⟩ := clock.identity_call
  have prior : LimitInput (byteView t.mem) f.config f.stage a := ⟨config,space.config.separate⟩
  refine ⟨site,?_⟩
  rw [atIdentity,same,writes]
  exact ((prior.step 152 (by decide) a.now.toBitVec).step 160 (by decide)
    (a.now.toBitVec + 1000)).config

end Discv5.Init.X86_64
