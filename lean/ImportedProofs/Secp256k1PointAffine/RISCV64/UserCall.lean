import ImportedProofs.Secp256k1PointAffine.RISCV64.Bounds
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserCertificates
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserReplay
import ImportedProofs.Discv5ReseedRISCV64.Trace

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure LinuxCaller (s : CPU) (parent : BorrowScope) (layout : TranslatedMemory)
    (ordinary : Addr → Prop) (entered : RegisterMachine) : Prop where
  entry : WrapperEntry s
  loan : ParentBorrow (scope s) parent
  observed : ∀ p, layout.observed p → parent.protected p
  platform : PeerPlatform layout ordinary entered s
  view : VirtualState layout entered s

theorem LinuxCaller.from_parent {initial s : CPU} {parent : BorrowScope} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {start entered : RegisterMachine}
    (entry : WrapperEntry s) (loan : ParentBorrow (scope s) parent)
    (observed : ∀ p, layout.observed p → parent.protected p)
    (platform : PeerPlatform layout ordinary start initial)
    (view : VirtualState layout entered s) (system : SystemRegistersAgree start entered)
    (permissions : SamePermission initial s) (physical : RAMFrame ordinary start entered) :
    LinuxCaller s parent layout ordinary entered := by
  refine ⟨entry, loan, observed, ⟨?_, platform.ownsOrdinary, ?_⟩, view⟩
  · intro m same
    exact platform.native m (system.trans same)
  · intro m t sys same frame current
    exact platform.ram m t (system.trans sys) (fun a => (permissions a).trans (same a))
      (physical.trans frame) current

def userObservation (events : List (List Access)) : List Access :=
  events.flatMap (fun step => step.flatMap nativeObservation)

structure UserRun {layout : TranslatedMemory} {ordinary : Addr → Prop} (entry : RegisterMachine)
    (s : CPU) (parent : BorrowScope) (events : List (List Access)) : Prop where
  budget : events.length ≤ stepBound
  loan : ∀ group ∈ events, ∀ a ∈ group, CallAccess parent (memoryEvent a)
  retires : ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
    ∃ actual final asts, UserPeerTrace layout ordinary entry peers events asts final ∧
      VirtualState layout final actual ∧ Result s actual parent ∧
      SystemRegistersAgree entry final ∧ RAMFrame ordinary entry final ∧ SamePermission s actual

theorem UserRun.native_loan {s : CPU} {parent : BorrowScope} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {entered : RegisterMachine} {events : List (List Access)}
    (run : UserRun (layout := layout) (ordinary := ordinary) entered s parent events)
    (observed : ∀ a, layout.observed a → parent.protected a) :
    ∀ a ∈ userObservation events, CallAccess parent (memoryEvent a) := by
  obtain ⟨_, _, _, trace, _⟩ := run.retires (List.replicate events.length none) (by simp)
  intro actual member
  obtain ⟨step, listed, hit⟩ := List.mem_flatMap.mp member
  obtain ⟨a, inside, granule⟩ := List.mem_flatMap.mp hit
  exact trace.native_loan observed run.loan step listed a inside actual granule

private theorem protected_image {s : CPU} {parent : BorrowScope}
    (entry : WrapperEntry s) (loan : ParentBorrow (scope s) parent) (r : Image)
    (i : Nat) (within : i < byteLength ((familyAt s.pc).bytes r)) :
    parent.protected ((familyAt s.pc).address r + BitVec.ofNat 64 i) := by
  apply loan.held
  apply Or.inl
  apply Or.inr
  apply wrapper_code_inside entry r
  exact caller_region_contains_offset _ (wrapper_code_valid entry r) i (by
    change i < byteLength ((familyAt s.pc).bytes r) + 2
    omega)

set_option maxRecDepth 60000 in
private theorem user_run_of_serial {s serial : CPU} {parent : BorrowScope}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    (call : LinuxCaller s parent layout ordinary entered) {events : List (List Access)}
    (run : Replay (familyAt s.pc) s events serial) (result : AffineResult s serial)
    (owned : ∀ group ∈ events, ∀ a ∈ group, CallAccess (scope s) (memoryEvent a))
    (budget : events.length ≤ stepBound)
    (schedule : MemorySchedule parent.protected)
    (stable : ∀ n q, SamePermission q (q.write (schedule.advance n q))) (tick : Nat) :
    UserRun (layout := layout) (ordinary := ordinary) entered s parent events := by
  have permit (group) (ran : group ∈ events) (a) (seen : a ∈ group) :
      CallAccess parent (memoryEvent a) := call.loan.access (owned group ran a seen)
  refine ⟨budget, permit, ?_⟩
  intro peers ticks
  obtain ⟨actual, final, asts, path, view, agreement, system, frame, permission⟩ :=
    replay_in_user_mode (affine_user_certificates s.pc) run call.entry.image schedule stable
      (protected_image call.entry call.loan)
      (fun group ran a seen => within_scope (permit group ran a seen))
      call.entry.codeAligned call.entry.codeExecutable call.observed call.platform
      call.view (BorrowAgreement.refl _ _) (fun _ _ => rfl) (fun _ => rfl)
      (RAMFrame.refl _ _) tick peers ticks
  exact ⟨actual, final, asts, path, view, finish_agreed call.entry call.loan result agreement,
    system, frame, permission⟩

theorem linux_user_call {s : CPU} {parent : BorrowScope} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {entered : RegisterMachine}
    (call : LinuxCaller s parent layout ordinary entered)
    (schedule : MemorySchedule parent.protected)
    (stable : ∀ n q, SamePermission q (q.write (schedule.advance n q))) (tick : Nat) :
    ∃ events, UserRun (layout := layout) (ordinary := ordinary) entered s parent events := by
  obtain ⟨states, _, serial, run, result, owned⟩ := serial_actual call.entry
  exact ⟨_, user_run_of_serial call run result owned (states.trace_bound call.entry.scoped)
    schedule stable tick⟩

theorem linux_user_equal {s t : CPU} {p q : BorrowScope} {leftLayout rightLayout : TranslatedMemory}
    {leftRAM rightRAM : Addr → Prop} {leftEntry rightEntry : RegisterMachine}
    (left : LinuxCaller s p leftLayout leftRAM leftEntry)
    (right : LinuxCaller t q rightLayout rightRAM rightEntry)
    (shared : SamePublic s t)
    (leftSchedule : MemorySchedule p.protected) (rightSchedule : MemorySchedule q.protected)
    (leftStable : ∀ n cpu, SamePermission cpu (cpu.write (leftSchedule.advance n cpu)))
    (rightStable : ∀ n cpu, SamePermission cpu (cpu.write (rightSchedule.advance n cpu)))
    (leftTick rightTick : Nat) :
    ∃ events,
      UserRun (layout := leftLayout) (ordinary := leftRAM) leftEntry s p events ∧
      UserRun (layout := rightLayout) (ordinary := rightRAM) rightEntry t q events := by
  obtain ⟨xs, xptr, lout, lrun, lresult, lowned⟩ := serial_actual left.entry
  obtain ⟨ys, yptr, rout, rrun, rresult, rowned⟩ := serial_actual right.entry
  have traceEq := Sequence.public_trace left.entry.scoped right.entry.scoped xptr yptr (wrapper_public shared)
  have l := user_run_of_serial left lrun lresult lowned (xs.trace_bound left.entry.scoped) leftSchedule leftStable leftTick
  have r := user_run_of_serial right rrun rresult rowned (ys.trace_bound right.entry.scoped) rightSchedule rightStable rightTick
  exact ⟨_, l, traceEq.symm ▸ r⟩

end Discv5.Imported.Secp256k1PointAffine.RISCV64
