import ImportedProofs.Secp256k1Sign.InitScopeARM64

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
open Discv5.RecordBuild.ARM64 (budget)
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature
variable {d : Fn}

def StartTrace.cost (tr : StartTrace) := tr.zero.length + tr.derive.length
def PointTrace.cost (tr : PointTrace) := tr.copy.length + tr.expand.length
def TableTrace.cost (tr : TableTrace) := tr.id.length + tr.key.length + tr.network.length
def TailTrace.cost (tr : TailTrace) := tr.copied.length + tr.cleared.length

theorem Started.cost {u v tr} (h : Started p s u v a tr) :
    tr.cost ≤ 1314 + KeyCall.budget := by
  obtain ⟨_,stage⟩ := h.stage
  exact Nat.add_le_add (le_of_eq stage.2.1) h.bound

def expandBudget := Crypto.Secp256k1.Decompress.ARM64.stepBound

theorem PointRun.cost {u v tr} (h : PointRun p s u v a d tr) :
    tr.cost ≤ 28 + expandBudget := by
  obtain ⟨_,move⟩ := h.move
  obtain ⟨_,_,expand⟩ := h.point
  exact Nat.add_le_add (le_of_eq move.2.1) expand.bound

theorem Setters.cost {z tr} (h : Setters g s a d z tr) : tr.cost ≤ 26200 := by
  obtain ⟨_,id⟩ := h.identity
  obtain ⟨_,key⟩ := h.key
  obtain ⟨_,net⟩ := h.endpoint
  exact Nat.add_le_add (Nat.add_le_add id.bound key.bound) net.bound

theorem Tail.cost {tr} (h : Tail p s a t tr) : tr.cost ≤ 153640 := by
  cases h with
  | rollback => exact Nat.zero_le _
  | published _ _ _ move _ _ clear =>
    simp only [TailTrace.cost,move.2.1,clear.2.1]
    decide

noncomputable def buildBudget (p : LeafPlan f) (s : State) (a : Config) :=
  match a.scalar with
  | none => 0
  | some d => budget p.link (invoke p.link f .build s) (a.record d)

theorem SignRun.cost {tr v} (h : SignRun p s v a d tr) (initial : State)
    (ok : a.scalar = some d) : tr.steps ≤ buildBudget p initial a := by
  obtain ⟨x,r,xs,scheduled,_⟩ := h.ran
  let call := h.site.mount r.grant r.cpu r.input
  obtain ⟨_,_,_,_,seen,eq,_⟩ := scheduled.1
  have bound := (seen.guarantees call.loans.resources).2.2.2
  rw [buildBudget,ok,eq]
  change _ ≤ budget p.link (invoke p.link f .build initial) (a.record d)
  have ip : call.cpu.pc = (invoke p.link f .build initial).pc := by
    change r.grant.cpu.pc = _
    rw [r.cpu]
    rfl
  unfold budget at *
  rw [← ip,← r.input]
  exact bound

end Discv5.Init.ARM64
