import ImportedProofs.Discv5HashRISCV64.RawAdmission
import ImportedProofs.Discv5ReseedRISCV64.WholeEffects

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 1500000

theorem ScheduledLocal.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {base : Addr} {m final : RegisterMachine} {peers code events}
    (path : ScheduledLocal layout ordinary linked base m peers code events final) : NativeEffects m final := by
  induction path with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ effects _ ih =>
    exact ((applyPeer_effects _ _).trans effects).trans ih

theorem VirtualKeccakTrace.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {P : Addr → Prop} {schedule : MemorySchedule P} {peers : Nat → Option (PeerWrite layout ordinary)}
    {tick count} {m final : RegisterMachine} {s out : CPU} {events}
    (path : VirtualKeccakTrace layout schedule peers tick count m s events final out) : NativeEffects m final := by
  induction path with
  | nil => exact .refl _
  | cons _ _ _ _ _ peer _ _ _ _ localEffects _ _ _ ih =>
    exact (peer.trans localEffects).trans ih

theorem SetupTrace.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {schedule : SetupSchedule layout ordinary linked s}
    {m final : RegisterMachine}
    (trace : SetupTrace layout ordinary linked s schedule m final) : NativeEffects m final := by
  cases trace with
  | complete prologue _ copyLinkEffects copy _ args selectTrace _ digestLinkEffects =>
    exact (((((prologue.nativeEffects.trans (applyPeer_effects _ _)).trans copyLinkEffects).trans
      copy.nativeEffects).trans args.nativeEffects).trans selectTrace.nativeEffects).trans
        ((applyPeer_effects _ _).trans digestLinkEffects)

theorem DigestTrace.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s child raw : CPU} {footprint : ChildFootprint}
    {schedule : HashSchedule layout ordinary linked s} {m final : RegisterMachine} {events}
    (trace : DigestTrace layout ordinary linked s schedule child footprint m raw events final) : NativeEffects m final := by
  cases trace with
  | sha _ _ path _ => exact path.nativeEffects
  | keccak _ _ _ path _ _ _ => exact path.nativeEffects

theorem ReturnedSchedule.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {kind : Target} {initial : CPU}
    {schedule : TailSchedule layout ordinary linked} {m final : RegisterMachine}
    (trace : ReturnedSchedule layout ordinary linked kind initial schedule m final) : NativeEffects m final := by
  cases trace with
  | complete jump restores ret =>
    by_cases sha : kind = .sha
    · rw [if_pos sha] at jump
      exact (jump.nativeEffects.trans restores.nativeEffects).trans ret.nativeEffects
    · rw [if_neg sha] at jump
      cases jump
      exact restores.nativeEffects.trans ret.nativeEffects

end Discv5.Hash.RISCV64
