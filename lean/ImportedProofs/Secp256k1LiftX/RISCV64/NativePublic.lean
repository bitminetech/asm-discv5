import ImportedProofs.Secp256k1LiftX.RISCV64.PublicReturn
import ImportedProofs.Secp256k1LiftX.RISCV64.Determinism

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (BorrowScope CallAccess)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (ParentBorrow UserPeerTrace)

structure NativeCall (s : CPU) where
  resources : EntryResources s
  constants : Constants s
  parent : BorrowScope
  layout : TranslatedMemory
  ordinary : Addr → Prop
  entry : RegisterMachine
  loan : ParentBorrow (scope s) parent
  outside : ¬ (imageAt s).Contains (s.reg 1)
  observed : ∀ a, layout.observed a → parent.protected a
  platform : PeerPlatform layout ordinary entry s
  view : VirtualState layout entry s
  schedule : MemorySchedule parent.protected
  scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q))
  tick : Nat

def NativeCall.follows {s : CPU} (c : NativeCall s) (events : List (List Access)) : Prop :=
  (∀ peers : List (Option (PeerWrite c.layout c.ordinary)), peers.length = events.length →
    ∃ actual final asts, UserPeerTrace c.layout c.ordinary c.entry peers events asts final ∧
      VirtualState c.layout final actual ∧ NativeResult s actual c.parent ∧
      SystemRegistersAgree c.entry final ∧ RAMFrame c.ordinary c.entry final ∧ SamePermission s actual ∧
      (∀ group ∈ events, ∀ access ∈ group, ∀ native ∈ nativeObservation access,
        CallAccess c.parent (memoryEvent native))) ∧
  (∀ group ∈ events, ∀ width, Access.fetch (s.reg 1) width ∉ group)

theorem SamePublic.in_view {a b : CPU} (shared : SamePublic a b) : SamePublic (wrapperView a) (wrapperView b) :=
  ⟨shared.pc, shared.stack, shared.output, shared.input, shared.link, shared.tag, shared.coordinate⟩

def NativeCall.commonPrefix {s : CPU} (_c : NativeCall s) (events : List (List Access)) : Prop :=
  ∀ observed out, Replay (images s.pc) s observed out →
    observed <+: events ∧ (out.pc = s.reg 1 → observed = events)

theorem native_public_return {a b : CPU} (shared : SamePublic a b) (ca : NativeCall a) (cb : NativeCall b) :
    ∃ events, events.length ≤ stepBound ∧ ca.follows events ∧ cb.follows events ∧
      ca.commonPrefix events ∧ cb.commonPrefix events := by
  obtain ⟨events, thinA, thinB, runA, runB, resultA, resultB, bound⟩ :=
    serial_public shared.in_view ca.resources.in_view cb.resources.in_view ca.constants.in_view cb.constants.in_view
  obtain ⟨_, replayA, effectA, accessA⟩ := scoped_return_access runA resultA
  obtain ⟨_, replayB, effectB, accessB⟩ := scoped_return_access runB resultB
  refine ⟨events, bound,
    native_from_serial ca.resources replayA effectA accessA ca.loan ca.outside ca.observed
      ca.platform ca.view ca.schedule ca.scheduleRights ca.tick,
    native_from_serial cb.resources replayB effectB accessB cb.loan cb.outside cb.observed
      cb.platform cb.view cb.schedule cb.scheduleRights cb.tick, ?_, ?_⟩
  · intro observed out run
    obtain ⟨pre, same⟩ := first_return_prefix ca.resources ca.outside replayA effectA.pc run
    exact ⟨pre, fun done => (same done).1⟩
  · intro observed out run
    obtain ⟨pre, same⟩ := first_return_prefix cb.resources cb.outside replayB effectB.pc run
    exact ⟨pre, fun done => (same done).1⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
