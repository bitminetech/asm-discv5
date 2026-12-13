import ImportedProofs.Secp256k1LiftX.RISCV64.Control
import ImportedProofs.Secp256k1LiftX.RISCV64.UserReplay
import ImportedProofs.Secp256k1PointAffine.RISCV64.Scheduled
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserGrants

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (ParentBorrow UserPeerTrace only_fetch)

theorem replay_no_prior_return_fetch {s start t : CPU} {events : List (List Access)}
    (c : EntryResources s) (ran : Replay (images s.pc) start events t)
    (returnOutside : ¬(imageAt s).Contains (s.reg 1)) :
    ∀ group ∈ events, ∀ width, Access.fetch (s.reg 1) width ∉ group := by
  induction ran with
  | nil => simp
  | @step here after r op tail fetched _ _ ih =>
    intro group listed width prior
    rcases List.mem_cons.mp listed with rfl | later
    · obtain ⟨pc, _⟩ := only_fetch prior
      have inside := c.fetch_inside r _ (fetch_inside (c.fetch_valid r) fetched)
      rw [pc] at returnOutside
      exact returnOutside inside
    · exact ih group later width prior

structure NativeResult (initial final : CPU) (parent : BorrowScope) : Prop where
  pc : final.pc = initial.reg 1
  stack : final.reg 2 = initial.reg 2
  restored : ∀ i : Fin 13, final.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    initial.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → final.reg r = initial.reg r
  status : final.reg 10 = if (representedInput initial).isSome then 0#64 else 5#64
  point : ∀ x, representedInput initial = some x → outputPoint initial final = x
  frame : ∀ p, parent.protected p → ¬(stackAt initial).Contains p → ¬(outputAt initial).Contains p →
    final.mem.cells p = initial.mem.cells p

  rejectedFrame : representedInput initial = none → ∀ p, parent.protected p → ¬(stackAt initial).Contains p →
    ¬(FieldSlot.x.region initial).Contains p → final.mem.read8 p = initial.mem.read8 p
  invalidFrame : ¬(recognizedTag (tagInput initial) ∧ (coordinateInput initial).value < prime) →
    ∀ p, parent.protected p → ¬(stackAt initial).Contains p → final.mem.read8 p = initial.mem.read8 p

private theorem native_result {s serial t : CPU} {parent : BorrowScope}
    (c : EntryResources s) (loan : ParentBorrow (scope s) parent)
    (result : SerialResult s serial) (same : BorrowAgreement parent.protected serial t)
    (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → serial.reg r = s.reg r) :
    NativeResult s t parent := by
  have reg (r) : t.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨same.pc.symm.trans result.pc, (reg _).trans result.stack,
    fun i => (reg _).trans (result.restored i), fun r h => (reg _).trans (platform r h),
    (reg _).trans result.status, ?_, ?_, ?_, ?_⟩
  · intro point h
    have coords (off : Nat) (fit : off + 32 ≤ (outputAt s).bytes) :
        readLimbs t.mem (Crypto.HMACSHA256.regionSlice (outputAt s) off 32).base =
          readLimbs serial.mem (Crypto.HMACSHA256.regionSlice (outputAt s) off 32).base :=
      read_limbs_of_agreement _ _ _ (regionSlice_valid _ _ _ c.outputRead.extent fit) (by change 32 ≤ 32; decide)
        (fun p hit => (same.memory p (loan.held p (.inr (.inr
          (regionSlice_inside _ _ _ c.outputRead.extent fit p hit))))).symm)
    unfold outputPoint
    rw [show readLimbs t.mem (outX s).base = _ from coords 0 (by change 32 ≤ 96; decide),
      show readLimbs t.mem (outY s).base = _ from coords 32 (by change 64 ≤ 96; decide),
      show readLimbs t.mem (outZ s).base = _ from coords 64 (by change 96 ≤ 96; decide)]
    exact result.validPoint point h
  · intro p held stack out
    exact (same.memory p held).symm.trans (result.frame p stack out)

  · intro none p held stack out
    exact (read8_of_cells (same.memory p held).symm).trans (result.rejectedFrame none p stack out)
  · intro invalid p held stack
    exact (read8_of_cells (same.memory p held).symm).trans (result.invalidFrame invalid p stack)

set_option maxRecDepth 100000 in
theorem native_from_serial {s serial : CPU} {parent : BorrowScope} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {entry : RegisterMachine}
    (c : EntryResources s) {events : List (List Access)}
    (replay : Replay (images s.pc) s events serial) (result : SerialResult s serial)
    (rawAccess : ∀ group ∈ events, ∀ access ∈ group, CallAccess (scope s) (memoryEvent access))
    (loan : ParentBorrow (scope s) parent)
    (outside : ¬ (imageAt s).Contains (s.reg 1))
    (seen : ∀ a, layout.observed a → parent.protected a)
    (platform : PeerPlatform layout ordinary entry s) (view : VirtualState layout entry s)
    (schedule : MemorySchedule parent.protected)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q))) (tick : Nat) :
    (∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
      ∃ actual final asts, UserPeerTrace layout ordinary entry peers events asts final ∧
        VirtualState layout final actual ∧ NativeResult s actual parent ∧
        SystemRegistersAgree entry final ∧ RAMFrame ordinary entry final ∧ SamePermission s actual ∧
        (∀ group ∈ events, ∀ access ∈ group, ∀ native ∈ nativeObservation access,
          CallAccess parent (memoryEvent native))) ∧
      (∀ group ∈ events, ∀ width, Access.fetch (s.reg 1) width ∉ group) := by
  have held (group : List Access) (h : group ∈ events) (access : Access) (yes : access ∈ group) :
      CallAccess parent (memoryEvent access) := by
    have own := rawAccess group h access yes
    exact ⟨fun p h => loan.held p (own.1 p h), fun p h => loan.exclusive p (own.2.1 p h), own.2.2⟩
  refine ⟨?_, replay_no_prior_return_fetch c replay outside⟩
  intro peers length
  obtain ⟨actual, final, asts, traced, out, same, system, ram, rights⟩ :=
    replay_in_user_mode (user_certificates s.pc) replay c.ready.loaded schedule scheduleRights
      (fun r i h => loan.held _ (c.code_held r i h)) (fun group h a seen => within_scope (held group h a seen))
      c.ready.executable.align c.executable seen platform view (BorrowAgreement.refl _ _)
      (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) tick peers length
  exact ⟨actual, final, asts, traced, out,
    native_result c loan result same (platform_registers replay c.ready.loaded),
    system, ram, rights, traced.native_loan seen held⟩

set_option maxRecDepth 100000 in
theorem native_return {s : CPU} {parent : BorrowScope} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {entry : RegisterMachine}
    (c : EntryResources s) (constants : Constants s)
    (loan : ParentBorrow (scope s) parent)
    (outside : ¬ (imageAt s).Contains (s.reg 1))
    (seen : ∀ a, layout.observed a → parent.protected a)
    (platform : PeerPlatform layout ordinary entry s) (view : VirtualState layout entry s)
    (schedule : MemorySchedule parent.protected)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q))) (tick : Nat) :
    ∃ events : List (List Access), events.length ≤ stepBound ∧ (∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
      ∃ actual final asts, UserPeerTrace layout ordinary entry peers events asts final ∧
        VirtualState layout final actual ∧ NativeResult s actual parent ∧
        SystemRegistersAgree entry final ∧ RAMFrame ordinary entry final ∧ SamePermission s actual ∧
        (∀ group ∈ events, ∀ access ∈ group, ∀ native ∈ nativeObservation access,
          CallAccess parent (memoryEvent native))) ∧
      (∀ group ∈ events, ∀ width, Access.fetch (s.reg 1) width ∉ group) := by
  obtain ⟨events, serial, replay, result, bound, rawAccess⟩ := serial_with_access c constants
  obtain ⟨native, first⟩ := native_from_serial c replay result rawAccess loan outside seen platform view
    schedule scheduleRights tick
  exact ⟨events, bound, native, first⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
