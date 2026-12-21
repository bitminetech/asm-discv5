import ImportedProofs.Secp256k1Sign.InitChargesARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64
open Discv5.RecordChange.ARM64 (linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope AccessEvent EnvironmentAccess DataRace)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : State} {a : Config} {l : LinkLayout} {scope : BorrowScope}
    {back key rc : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn)
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {d : Fn}

def seedBudget := Discv5.Reseed.ARM64.stepsRequired
def hashBudget := RecordBuild.ARM64.digestBudget 64
def EntropyTrace.cost (tr : EntropyTrace) :=
  tr.hash.length + tr.seed.length

theorem DigestRun.cost {tr} (h : DigestRun p s t a d tr) : tr.length ≤ hashBudget := by
  have limit := h.call.2.2.2.2
  obtain ⟨_,size,_,mode⟩ := h.site.args (l := p.link)
  rw [Hash.ARM64.instructionBound,Hash.ARM64.digestBound,Hash.ARM64.selector,mode,
    if_neg (by decide : (1 : BitVec 64) ≠ 0#64),Hash.ARM64.count,size] at limit
  exact limit

theorem SeedRun.cost {tr} (h : SeedRun p label s t a d tr) : tr.length = seedBudget := by
  obtain ⟨r,done⟩ := h.call
  exact done.length

theorem EntropyRun.cost {u tr} (h : EntropyRun p label s t u a d tr) :
    tr.cost ≤ hashBudget + seedBudget :=
  Nat.add_le_add h.hash.cost (le_of_eq h.seed.cost)

end Discv5.Init.ARM64
