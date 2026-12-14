import Proofs.Discv5IDVerifyRISCV64Frame
import Proofs.Discv5IDVerifyRISCV64VerifierEffects

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite NativeEffects)

theorem CopyPrefix.effects {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered final : RegisterMachine}
    {linked : LinkLayout} {initial s : CPU} {peers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))} {copy : CopyEdge}
    (prefixRun : CopyPrefix layout ordinary entered initial linked peers prefixPeers copy final s) :
    NativeEffects entered final := by
  induction prefixRun with
  | start localRun => exact localRun.nativeEffects
  | challenge _ stage ih | ephemeral _ stage ih | destination _ stage ih => exact ih.trans stage.effects

theorem VerifyStage.effects {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {entered hashedNative final : RegisterMachine} {initial hashed returned : CPU}
    {argumentPeers : List (Option (PeerWrite layout ordinary))} {callPeer : Option (PeerWrite layout ordinary)}
    {env : Nat → Option (PeerWrite layout ordinary)} {tailPeers : Nat → CPU → List (Option (PeerWrite layout ordinary))}
    (verified : VerifyStage layout ordinary linked entered hashedNative final initial hashed returned
      argumentPeers callPeer env tailPeers) : NativeEffects hashedNative final := by
  obtain ⟨ready, child, middle, groups, instructions, arguments, branch, body, branchEffects, context,
    returnedView, _, _, _, earliest, tail⟩ := verified.run
  have arrival := returnedView.regs.pc.trans (congrArg some verified.call.result.pc)
  have nativeRun := user_trace_first_return (env := env) (tick := 0) body (by simp only [peerWindow, List.range_eq_range']) arrival earliest
  exact (((arguments.nativeEffects.trans branchEffects).trans (context.effects env nativeRun)).trans tail.nativeEffects)

theorem ObservedInvocation.effects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {initial logical : CPU} {entered final : RegisterMachine}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    (run : ObservedInvocation layout ordinary linked env tick entered final initial logical) :
    NativeEffects entered final := by
  obtain ⟨_, _, _, _, _, _, _, _, _, earlier, fourth, _, digest, verify, _⟩ := run.run
  exact ((earlier.effects.trans fourth.effects).trans digest.effects).trans verify.effects

end Discv5.IDVerify.RISCV64
