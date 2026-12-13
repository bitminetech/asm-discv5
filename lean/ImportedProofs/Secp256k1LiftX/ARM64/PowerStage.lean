import ImportedProofs.Secp256k1LiftX.ARM64.CallStage
import ImportedProofs.Secp256k1LiftX.ARM64.ChildTransport
import Proofs.P256ModPow.ARMEqual

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline (BorrowScope)
open Arm64 (State)
open Crypto.P256.ModPow.ARM64 (Invocation)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)

attribute [local irreducible] Invocation.returned Invocation.trace

theorem power_stage {base : Word} {s : State} (power : Invocation (powAddress base))
    (pc : s.pc = base + BitVec.ofNat 64 (Call.squareRoot.offset - 16))
    (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) (entered : power.cpu = Call.squareRoot.enteredState s) :
    LinkedExecution (images base) s (Call.squareRoot.headEvents s ++ power.trace) power.returned ∧
      power.returned.pc = base + BitVec.ofNat 64 (Call.squareRoot.offset + 4) ∧
      power.returned.sp = s.sp ∧ power.returned.status = .Running := by
  have entry := Call.squareRoot.entered s base pc
  refine ⟨(Call.squareRoot.head_path pc loaded live).append ?_, ?_, ?_, power.returned_status⟩
  · rw [← entered]
    exact power_replay power.execution
  · rw [power.returned_pc, entered]
    exact entry.link
  · rw [power.returned_stack, entered]
    exact entry.stack

theorem power_child_schedule {base : Word} {s : State} {parent : BorrowScope}
    (power : Invocation (powAddress base))
    (admitted : power.cpu = Child.pow.view base s)
    (loans : ChildBorrow parent (Child.pow.scope base s))
    (stable : ∀ p, (Child.pow.scope base s).protected p → s.mem.isLazyFree p = false)
    (world : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    ∃ out, LinkedSchedule (images base) world tick s power.trace out ∧
      ChildEffect s power.returned out parent (Child.pow.scope base s) := by
  apply Child.transport .pow _ loans stable world tick
  rw [← admitted]
  exact power_replay power.execution

end Discv5.Imported.Secp256k1LiftX.ARM64
