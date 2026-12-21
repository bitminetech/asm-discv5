import ImportedProofs.Secp256k1Sign.InitChargesRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

open Discv5.RecordBuild.RISCV64 (hashTicks digestBudget keccakSteps)
open Discv5.IDVerify.RISCV64 (hashSetupSteps)
open Discv5.Hash.RISCV64 (hashMessage rawBytes_size)
open Discv5.Reseed.RISCV64 (prefixSites resumeSites restoreSites ReseedSchedule)
open LeanRV64D

def seedCost {layout} (plan : ReseedSchedule layout label) :=
  plan.beforeCopy.length + 1 + plan.copy.length + plan.beforeSHA.length + 1 +
    plan.sha.length + plan.restore.length

def seedBudget :=
  prefixSites.length + 1 + 226 + resumeSites.length + 1 + callSteps 64 + restoreSites.length

def EntropyCharge (p : LeafPlan f) (label : SeedLabel) (a : Config) (tr : EntropyTrace) (n : Nat) :=
  ∃ s t u d, ∃ (r : SeedAccess p label u), ∃ last v,
    DigestRun p s t a d tr.hash ∧
    u = atSeed t a ∧
    Reseeding.Return p.layout label p.copy (reseedImage p.link) (f.target p.link .reseed)
      (invoke p.link f .reseed u) r.m a r.plan tr.seed v last ∧
    n = hashTicks (IDSign.RISCV64.hashImage p.link) (invoke p.link f .hash s) + seedCost r.plan

theorem DigestRun.cost {tr} (h : DigestRun p s t a d tr) :
    hashTicks (IDSign.RISCV64.hashImage p.link) (invoke p.link f .hash s) =
      digestBudget p.link 64 := by
  have count : ((invoke p.link f .hash s).reg 11).toNat = 64 :=
    congrArg BitVec.toNat (h.site.args (l := p.link)).2.1
  have size : (hashMessage (invoke p.link f .hash s)).bytes.size = 64 :=
    (rawBytes_size _).trans count
  simp only [hashTicks,hashSetupSteps,keccakSteps,Crypto.Keccak256.RISCV64.callCode,count,size,digestBudget]

theorem EntropyRun.cost {tr} (h : EntropyRun p label s t u a d tr) :
    EntropyCharge p label a tr (digestBudget p.link 64 + seedBudget) := by
  obtain ⟨r,last,run⟩ := h.seed.call
  refine ⟨_,t,_,d,r,last,u,h.hash,rfl,run,?_⟩
  rw [h.hash.cost,seedCost,r.plan.beforeCopyTicks,r.plan.copyTicks,r.plan.beforeSHATicks,
    r.plan.shaTicks,r.plan.restoreTicks]
  rfl

end Discv5.Init.RISCV64
