import ImportedProofs.Discv5ReseedRISCV64.WholePublic

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 22000
set_option maxHeartbeats 5800000

theorem applyPeer_effects {layout : TranslatedMemory} {ordinary : Addr → Prop} (m : RegisterMachine)
    (peer : Option (PeerWrite layout ordinary)) : NativeEffects m (applyPeer m peer) := by
  cases peer <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ObservedPeerLocalPath.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {which : LinkedImage} {base : Addr} {m final : RegisterMachine} {schedule code trace}
    (path : ObservedPeerLocalPath layout ordinary which base m schedule code trace final) :
    NativeEffects m final := by
  induction path with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ _ effect _ ih =>
    exact ((applyPeer_effects _ _).trans effect).trans ih

theorem ObservedPeerSHAPath.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {m final : RegisterMachine} {schedule code trace}
    (path : ObservedPeerSHAPath layout ordinary base m schedule code trace final) :
    NativeEffects m final := by
  induction path with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ _ _ _ effect _ ih =>
    exact ((applyPeer_effects _ _).trans effect).trans ih

theorem ObservedPeerBranch.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {which : LinkedImage} {child : Child} {base : Addr} {m final : RegisterMachine}
    {peer : Option (PeerWrite layout ordinary)}
    (branch : ObservedPeerBranch layout ordinary which child base m peer final) :
    NativeEffects m final :=
  (applyPeer_effects m peer).trans branch.effects

theorem copyRetires_effects {base : Addr} {m final : RegisterMachine}
    {events : List Discv5.Copy.RISCV64.Access} (run : Discv5.Copy.RISCV64.Retires base m events final) :
    NativeEffects m final := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ _ keeps _ ih =>
    exact (show NativeEffects _ _ from ⟨keeps.effects,keeps.tags,keeps.choice,keeps.counter⟩).trans ih

theorem ScheduledCopyPath.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {m final : RegisterMachine} {schedule events}
    (path : ScheduledCopyPath layout ordinary base m schedule events final) :
    NativeEffects m final := by
  induction path with
  | nil => exact .refl _
  | cons one _ ih =>
    exact ((applyPeer_effects _ _).trans (copyRetires_effects one)).trans ih

theorem ScheduledReseedRun.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : CopyLayout} {which : LinkedImage} {base : Addr} {plan : ReseedSchedule layout ordinary}
    {m final : RegisterMachine} {trace : ReseedObservation}
    (run : ScheduledReseedRun layout ordinary p which base plan m trace final) : NativeEffects m final := by
  cases run with
  | intro prefixRun copyJAL copyRun _ resumeRun shaJAL shaRun restoreRun =>
    exact (((((prefixRun.nativeEffects.trans copyJAL.nativeEffects).trans
      copyRun.nativeEffects).trans resumeRun.nativeEffects).trans shaJAL.nativeEffects).trans
      shaRun.nativeEffects).trans restoreRun.nativeEffects

end Discv5.Reseed.RISCV64
