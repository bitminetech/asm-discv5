import ImportedProofs.Secp256k1Sign.ProtectionRISCV64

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


open Discv5.Reseed.RISCV64 (applyPeer_effects)

theorem Linux.Trace.effects {base m out peers events asts}
    (trace : Linux.Trace base layout ordinary m peers events asts out) : NativeEffects m out := by
  induction trace with
  | curve _ effects => exact effects
  | mac run =>
    induction run with
    | nil => exact .refl _
    | cons _ _ _ _ _ _ effects _ ih =>
      exact ((applyPeer_effects _ _).trans effects).trans ih
  | join _ _ left right => exact left.trans right

theorem CopyPrefix.effects {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered final : RegisterMachine}
    {linked : LinkLayout} {initial s : CPU} {peers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))} {copy : CopyEdge}
    (prefixRun : CopyPrefix layout ordinary entered initial linked peers prefixPeers copy final s) :
    NativeEffects entered final := by
  induction prefixRun with
  | start localRun => exact localRun.nativeEffects
  | challenge _ stage ih | ephemeral _ stage ih | destination _ stage ih => exact ih.trans stage.effects


theorem Execution.effects {schedule : MemorySchedule scope.protected} {trace cost done after}
    (h : Execution layout ordinary linked env tick entered s schedule trace cost done after) :
    NativeEffects entered done := by
  obtain ⟨a,_,_,_,_,fin,_,_,_⟩ := h
  obtain ⟨_,body,complete⟩ := fin.run
  obtain ⟨_,run,_⟩ := body.native
  obtain ⟨_,args,_,branch⟩ := a.issued.issue.run
  have copies := a.pre.past.effects.trans a.pre.fourth.effects
  have setup := (copies.trans a.pre.hash.effects).trans args.nativeEffects
  have issued := setup.trans ((applyPeer_effects _ _).trans branch)
  exact (issued.trans run.effects).trans complete.suffix.nativeEffects

end Discv5.IDSign.RISCV64
