import ImportedProofs.Secp256k1Sign.InitScopeX86_64

namespace Discv5.Init.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64 (Covered covered_add covered_self parent_append popTrace popped_view)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution)
set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction release_step pop_step)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Poly1305.X86_64 (callerEnter move)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)


open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot releaseFrame)

open Crypto.Baseline (BorrowScope AccessEvent)
variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : Cpu} {a : Config} {l : LinkLayout} {scope : BorrowScope}

open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.X86_64 (budget)
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature
variable {d : Fn}

def StartTrace.cost (tr : StartTrace) := tr.zero.length + tr.derive.length
def PointTrace.cost (tr : PointTrace) := tr.copy.length + tr.expand.length
def TableTrace.cost (tr : TableTrace) := tr.id.length + tr.key.length + tr.network.length
def TailTrace.cost (tr : TailTrace) := tr.copied.length + tr.cleared.length

theorem Started.cost {u v tr} (h : Started p s u v a tr) :
    tr.cost ≤ 2101 + KeyCall.budget := by
  obtain ⟨_,stage⟩ := h.stage
  exact Nat.add_le_add (le_of_eq stage.2.1) h.bound

def expandBudget := Discv5.Imported.Secp256k1Decompress.X86_64.maxSteps

theorem PointRun.cost {u v tr} (h : PointRun p s u v a d tr) :
    tr.cost ≤ 36 + expandBudget := by
  obtain ⟨_,move⟩ := h.move
  obtain ⟨_,_,expand⟩ := h.point
  exact Nat.add_le_add (le_of_eq move.2.1) expand.bound

theorem Setters.cost {z tr} (h : Setters g s a d z tr) : tr.cost ≤ 26200 := by
  obtain ⟨_,id⟩ := h.identity
  obtain ⟨_,key⟩ := h.key
  obtain ⟨_,net⟩ := h.endpoint
  exact Nat.add_le_add (Nat.add_le_add id.bound key.bound) net.bound

theorem Tail.cost {tr} (h : Tail p s a t tr) : tr.cost ≤ 245401 := by
  cases h with
  | rollback => exact Nat.zero_le _
  | published _ _ _ move _ _ clear =>
    simp only [TailTrace.cost,move.2.1,clear.2.1]
    decide

noncomputable def buildBudget (p : LeafPlan f) (s : Cpu) (a : Config) :=
  match a.scalar with
  | none => 0
  | some d => budget p.link (invoke p.link f .build s) (a.record d)

theorem SignRun.cost {tr v} (h : SignRun p s v a d tr) (initial : Cpu)
    (ok : a.scalar = some d) : tr.steps ≤ buildBudget p initial a := by
  obtain ⟨x,r,xs,scheduled,_⟩ := h.ran
  let call := h.site.mount p.space r.grant r.cpu r.input
  obtain ⟨_,_,_,_,seen,eq,_⟩ := scheduled.1
  have bound := (seen.guarantees call.loans.resources).2.2.2
  rw [buildBudget,ok,eq]
  change _ ≤ budget p.link (invoke p.link f .build initial) (a.record d)
  have ip : call.cpu.rip = (invoke p.link f .build initial).rip := by
    change r.grant.cpu.rip = _
    rw [r.cpu]
    rfl
  unfold budget at *
  rw [← ip,← r.input]
  exact bound

end Discv5.Init.X86_64
