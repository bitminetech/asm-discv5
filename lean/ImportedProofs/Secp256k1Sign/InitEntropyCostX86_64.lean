import ImportedProofs.Secp256k1Sign.InitChargesX86_64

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
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {d : Fn}

def seedBudget := 29 + 1 + Crypto.X86_64.callSteps 64 + 8
def hashBudget := 60333
def EntropyTrace.cost (tr : EntropyTrace) :=
  tr.hash.length + tr.seed.events.length

theorem DigestRun.cost {tr} (h : DigestRun p s t a d tr) : tr.length ≤ hashBudget := by
  obtain ⟨_,_,run,rfl⟩ := h.call
  have limit := run.2.2.2
  rw [Hash.X86_64.instructionBound] at limit
  split at limit
  · exact limit.trans (by decide)
  · exact limit

open Discv5.Reseed.X86_64 (preparationTrace_length restorationTrace_length message_size) in
theorem SeedRun.cost {tr} (h : SeedRun p label s t a d tr) : tr.events.length = seedBudget := by
  obtain ⟨r,done⟩ := h.call
  have actual := done.ran.audited (h.site.loan p.space p.aligned r.grant)
  obtain ⟨_,_,_,_,hashed,_⟩ := actual.serial.intermediate
  have before : tr.before.length = 29 := by rw [actual.beforePublic,preparationTrace_length];rfl
  have branch : tr.call.length = 1 := by rw [actual.callPublic];rfl
  have after : tr.after.length = 8 := by rw [actual.afterPublic,restorationTrace_length];rfl
  simp only [Reseeding.Trace.events,List.length_append,before,branch,after,hashed.steps,message_size,seedBudget]

theorem EntropyRun.cost {u tr} (h : EntropyRun p label s t u a d tr) :
    tr.cost ≤ hashBudget + seedBudget :=
  Nat.add_le_add h.hash.cost (le_of_eq h.seed.cost)

end Discv5.Init.X86_64
