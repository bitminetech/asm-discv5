import Proofs.Discv5IDVerifyRISCV64Verify

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace replay_frame write_event only_fetch)
open Discv5.Imported.Secp256k1Verify.RISCV64 (Entry CallableEntry CurveConstants UserResult acceptedBound
  scope stack destination fetchRegion images replay_in_user_mode platform_registers)

def VerifierObserved (layout : TranslatedMemory) (events : List (List Access)) : Prop :=
  ∀ a ∈ events.flatten.flatMap Discv5.Reseed.RISCV64.nativeObservation, a.Within layout.observed

theorem verifier_observed {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m out : RegisterMachine} {peers events instructions} {callee : CPU}
    (trace : UserPeerTrace layout ordinary m peers events instructions out)
    (covered : ∀ a, (scope callee).protected a → layout.observed a)
    (owned : ∀ step ∈ events, ∀ a ∈ step, Crypto.Baseline.CallAccess (scope callee) (memoryEvent a)) :
    VerifierObserved layout events := by
  let parent : Crypto.Baseline.BorrowScope := ⟨layout.observed, layout.observed⟩
  have widened (group) (member : group ∈ events) (a) (seen : a ∈ group) :
      Crypto.Baseline.CallAccess parent (memoryEvent a) := by
    have live := owned group member a seen
    exact ⟨fun p h => .inl (covered p (live.1 p h)),
      fun p h => covered p (.inr (live.2.1 p h)), live.2.2⟩
  intro a seen
  obtain ⟨raw, occurrences, granule⟩ := List.mem_flatMap.mp seen
  obtain ⟨group, listed, rawSeen⟩ := List.mem_flatten.mp occurrences
  have safe := within_scope (trace.native_loan (parent := parent) (fun _ h => .inl h)
    widened group listed raw rawSeen a granule)
  exact fun i fit => (safe i fit).elim id id

private theorem verifier_before_continuation {initial start out : CPU} {events : List (List Access)}
    (entry : Entry initial) (path : Linked.Replay (images initial.pc) start events out) :
    ∀ step ∈ events, ∀ width, Access.fetch (initial.reg 1) width ∉ step := by
  induction path with
  | nil => simp
  | @step before after r op rest fetched _ _ ih =>
    intro group member width continuation
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨pc, _⟩ := only_fetch continuation
      have inside := entry.fetch_inside fetched
      rw [← pc] at inside
      exact entry.outLink inside
    · exact ih group later width continuation

set_option maxRecDepth 100000 in
set_option maxHeartbeats 9500000 in
theorem verifier_replay_in_caller_view {s initial : CPU} {m entered : RegisterMachine}
    {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (loaded : CallableEntry s) (curve : CurveConstants s)
    (physicalScope : ∀ a, (scope s).protected a → layout.observed a)
    (executable : ∀ r, initial.mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true)
    (platform : PeerPlatform layout ordinary entered initial) (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m) (env : Nat → Option (PeerWrite layout ordinary)) :
    ∃ out final events instructions,
      UserPeerTrace layout ordinary m ((List.range events.length).map env) events instructions final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame ordinary m final ∧ SamePermission initial out ∧ UserResult s out ∧
      events.length ≤ acceptedBound ∧ VerifierObserved layout events ∧
      (∀ step ∈ events, ∀ width, Access.fetch (s.reg 1) width ∉ step) ∧
      (∀ p, layout.observed p → ¬(stack s).Contains p → ¬(destination s).Contains p →
        out.mem.cells p = s.mem.cells p) := by
  obtain ⟨serial, events, path, result, bound, access⟩ := loaded.serial_owned curve
  let covered (p : Addr) := (scope s).protected p ∨ layout.observed p
  let idle : MemorySchedule covered := ⟨fun _ cpu => cpu.mem, fun _ _ _ _ => rfl⟩
  have within (r) (i : Nat) (hi : i < byteLength ((images s.pc).bytes r)) :
      covered ((images s.pc).address r + BitVec.ofNat 64 i) :=
    .inl (.inl (.inl (loaded.geometry.code_within r i (by
      change i < byteLength ((images s.pc).bytes r) + 2
      omega))))
  obtain ⟨actual, final, instructions, trace, projected, agrees, stable, frame, permissions⟩ :=
    replay_in_user_mode path loaded.geometry.loaded idle (fun _ _ _ => rfl) within
      (fun group member a included i fit => .inl (within_scope (access group member a included) i fit))
      (loaded.geometry.executable .verify).align executable
      (fun _ seen => .inr seen) platform view (BorrowAgreement.refl covered s) system rights metadata 0
      ((List.range events.length).map env) (by simp)
  have restricted : BorrowAgreement (scope s).protected serial actual :=
    ⟨agrees.pc, agrees.registers, fun p held => agrees.memory p (.inl held)⟩
  have reg (r : Reg) : actual.reg r = serial.reg r := by simp only [CPU.reg, agrees.registers]
  have callerResult : UserResult s actual :=
    ⟨loaded.peer_result result restricted,
      (reg _).trans (platform_registers path loaded.geometry.loaded _ (.inl rfl)),
      (reg _).trans (platform_registers path loaded.geometry.loaded _ (.inr rfl))⟩
  refine ⟨actual, final, events, instructions, trace, projected, stable, frame, permissions,
    callerResult, bound, verifier_observed trace physicalScope access, verifier_before_continuation loaded.geometry path, ?_⟩
  intro p observed offStack offOutput
  refine (agrees.memory p (.inr observed)).symm.trans (replay_frame path p ?_)
  intro group member a included writing
  exact ((access group member a included).2.1 p (write_event writing)).elim offStack offOutput

end Discv5.IDVerify.RISCV64
