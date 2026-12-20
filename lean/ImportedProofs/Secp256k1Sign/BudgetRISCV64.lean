import ImportedProofs.Secp256k1Sign.PairedRISCV64

namespace Discv5.IDSign.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform SamePermission KeepsEager
  NativeEffects applyPeer PeerLocalPath VirtualState)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {entered m previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {scope : BorrowScope}


open Discv5.Copy.RISCV64 (Placement)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open Discv5.Reseed.RISCV64 (nativeObservation)
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

variable {layoutB : TranslatedMemory} {ordinaryB : Addr → Prop}
    {envB : Nat → Option (PeerWrite layoutB ordinaryB)} {tickB : Nat}
    {enteredB mB previousB finalB : RegisterMachine} {t domainB challengeB ephemeralB beforeB priorB : CPU}
    {scopeB : BorrowScope}


variable {p q : Placement} {schedule : MemorySchedule scope.protected} {scheduleB : MemorySchedule scopeB.protected}

open Discv5.Hash.RISCV64 (message_size prefixBlock digestArgsBlock restoreBlock)
open Discv5.IDVerify.RISCV64 (hashSHASteps hashSetupSteps)

noncomputable def invocationBound (linked : LinkLayout) : Nat :=
  67 + (7 * 155 + 8) + (7 * 155 + 2 + 64 + callSteps 155) +
    Crypto.Secp256k1.Sign.RISCV64.instructionBudget (signAddress linked)

theorem wrapper_prefix_budget (linked : LinkLayout) (before : CPU) (tick : Nat)
    (count : (hashEntry linked (Edge.digest.prepare before)).reg 11 = 155) :
    signBodyTick linked before tick - tick ≤ 49 + (7 * 155 + 8) + (7 * 155 + 2 + 64 + callSteps 155) := by
  unfold signBodyTick signArgumentsTick hashBodyTick digestArgumentsTick hashSHASteps hashSetupSteps
  have countNat : ((hashEntry linked (Edge.digest.prepare before)).reg 11).toNat = 155 := by rw [count]; decide
  rw [message_size, countNat]
  simp only [CopyEdge.scheduleOffset, CopyEdge.steps]
  have h : (entryPrefix linked).length + ((CopyEdge.domain).edge.arguments linked).length +
      ((CopyEdge.challenge).edge.arguments linked).length + ((CopyEdge.ephemeral).edge.arguments linked).length +
      ((CopyEdge.destination).edge.arguments linked).length + (Edge.digest.arguments linked).length +
      (Edge.sign.arguments linked).length + 6 ≤ 49 := by cases linked <;> decide
  have hash : (prefixBlock (hashImage linked)).length + (digestArgsBlock (hashImage linked)).length +
      (restoreBlock (hashImage linked)).length + 5 ≤ 64 := by cases linked <;> decide
  simp only [CopyEdge.size]
  omega

theorem tail_budget (linked : LinkLayout) (returned : CPU) : (TailBlock linked returned).length ≤ 18 := by
  unfold TailBlock
  cases decide (returned.reg 10#5 = 4#64) <;> cases linked <;> decide


theorem Execution.budget {trace cost done after}
    (h : Execution layout ordinary linked env tick entered s schedule trace cost done after) :
    cost ≤ invocationBound linked := by
  obtain ⟨a,_,events,out,_,fin,_,rfl,_⟩ := h
  obtain ⟨_,body,_⟩ := fin.run
  have prefixBound := wrapper_prefix_budget linked a.before tick
    (hash_arguments_from_copies a.pre.copies.sequence linked).2.1
  have bound := body.run.2.2.2.1
  have tail := tail_budget linked out
  unfold steps invocationBound
  omega

end Discv5.IDSign.RISCV64
