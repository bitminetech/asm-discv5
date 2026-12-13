import ImportedProofs.Secp256k1LiftX.RISCV64.SerialReturn

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (memoryEvent)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.Keccak256 (byteLength)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (scopedView view_loaded view_executable view_readable view_writable view_octets view_scoped
    view_perm view_lazy scopedPerm view_rights limbs_octets replay_transport replay_frame write_event)

theorem EntryResources.fetch_valid {s : CPU} (c : EntryResources s) (r : Routine) :
    (fetchRegion s.pc r).Valid := by
  rw [child_fetch_within]
  exact regionSlice_valid _ _ _ c.imageRead.extent (child_fetch_fits _)

theorem EntryResources.fetch_inside {s : CPU} (c : EntryResources s) (r : Routine) (p : Addr)
    (hit : (fetchRegion s.pc r).Contains p) : (imageAt s).Contains p := by
  rw [child_fetch_within] at hit
  exact regionSlice_inside _ _ _ c.imageRead.extent (child_fetch_fits _) p hit

theorem EntryResources.code_held {s : CPU} (c : EntryResources s) (r : Routine) (i : Nat)
    (hit : i < byteLength ((images s.pc).bytes r)) :
    (scope s).protected ((images s.pc).address r + BitVec.ofNat 64 i) :=
  .inl (.inl (c.fetch_inside r _ (caller_region_contains_offset _ (c.fetch_valid r) i (by
    change i < byteLength ((images s.pc).bytes r) + 2
    omega))))

noncomputable def wrapperView (s : CPU) : CPU := scopedView (scope s) s

theorem scope_view (s : CPU) : scope (wrapperView s) = scope s := rfl

private theorem scoped_fetch {s : CPU} (c : EntryResources s) (r : Routine) :
    (wrapperView s).mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true := by
  apply view_executable (c.executable r)
  intro i hit
  exact .inl (.inl (c.fetch_inside r _ (caller_region_contains_offset _ (c.fetch_valid r) i hit)))

theorem EntryResources.in_view {s : CPU} (c : EntryResources s) : EntryResources (wrapperView s) := by
  let borrow := scope s
  have rd := view_readable (scope := borrow) c.stackRead (fun _ hit => .inr (.inl hit))
  have wr := view_writable (scope := borrow) c.stackWrite (fun _ hit => .inl hit)
  have ord := view_readable (scope := borrow) c.outputRead (fun _ hit => .inr (.inr hit))
  have owr := view_writable (scope := borrow) c.outputWrite (fun _ hit => .inr hit)
  have img := view_readable (scope := borrow) c.imageRead (fun _ hit => .inl (.inl hit))
  have source (p : Addr) (hit : (inputAt s).Contains p) : (wrapperView s).mem.canRead p 1 = true := by
    have held : borrow.protected p := .inl (.inr hit)
    change (scopedView borrow s).mem.canRead p 1 = true
    simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, view_perm,
      view_lazy, scopedPerm, held]
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Perm.r]
      using c.inputRead p hit
  have ready : Grants s.pc (wrapperView s) := by
    refine ⟨view_loaded c.ready.loaded, ⟨c.ready.executable.align, ?_⟩⟩
    have ext := scoped_fetch c .lift
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hit
    have base : (fetchRegion s.pc Routine.lift).base = s.pc := by
      simp [fetchRegion, images, Routine.offset]
    rw [base] at ext
    exact (allPerm_true_iff _ _ _ _).mp ext i (by change i < byteLength instructions + 2; omega)
  exact ⟨ready, c.stackSize, c.stackAligned, c.linkEven, rd, wr, c.inputValid, source, ord, owr, img,
    scoped_fetch c, c.stackInput, c.stackOutput, c.stackImage, c.outputInput, c.outputImage⟩

theorem Constants.in_view {s : CPU} (c : Constants s) : Constants (wrapperView s) := by
  have same := (view_octets (scope s) s).memory
  constructor
  · exact (congrArg Words.value (limbs_octets same _)).trans c.modulus
  · exact (congrArg BitVec.toNat (same.read64 _)).trans c.inverse
  · exact (congrArg Words.value (limbs_octets same _)).trans c.r2
  · exact (congrArg Words.value (limbs_octets same _)).trans c.seven
  · exact (congrArg Words.value (limbs_octets same _)).trans c.one
  · exact (congrArg Words.value (limbs_octets same _)).trans c.exponent

theorem represented_input_view (s : CPU) : representedInput (wrapperView s) = representedInput s := rfl

theorem scoped_return_access {s serial : CPU} {events : List (List Crypto.RISCV64.Access)}
    (replay : Replay (images s.pc) (wrapperView s) events serial)
    (result : SerialResult (wrapperView s) serial) :
    ∃ out, Replay (images s.pc) s events out ∧ SerialResult s out ∧
      ∀ group ∈ events, ∀ access ∈ group, CallAccess (scope s) (memoryEvent access) := by
  have sc : ScopedPermissions (scope s) (wrapperView s).mem := view_scoped _ _
  have ownership := replay.borrowed_accesses sc
  obtain ⟨out, actual, same⟩ := replay_transport replay (view_octets _ _) (view_rights _ _)
  have registers (r) : out.reg r = serial.reg r :=
    congrArg (fun gprs => (CPU.mk 0 gprs out.mem).reg r) same.registers.symm
  refine ⟨out, actual, ⟨same.pc.symm.trans result.pc, (registers _).trans result.stack,
    fun i => (registers _).trans (result.restored i), ?_, ?_, ?_, ?_, ?_⟩, ownership⟩
  · exact (registers _).trans result.status
  · intro point h
    have values : outputPoint s out = outputPoint s serial := by
      unfold outputPoint
      rw [limbs_octets same.memory (outX s).base, limbs_octets same.memory (outY s).base,
        limbs_octets same.memory (outZ s).base]
    exact values.trans (result.validPoint point h)
  · intro p stack output
    apply replay_frame actual p
    intro group located a member writes
    exact ((ownership group located a member).2.1 p (write_event writes)).elim stack output

  · intro none p stack out
    exact (same.memory p).symm.trans (result.rejectedFrame none p stack out)
  · intro invalid p stack
    exact (same.memory p).symm.trans (result.invalidFrame invalid p stack)

theorem serial_with_access {s : CPU} (c : EntryResources s) (constants : Constants s) :
    ∃ events out, Replay (images s.pc) s events out ∧ SerialResult s out ∧ events.length ≤ stepBound ∧
      ∀ group ∈ events, ∀ access ∈ group, CallAccess (scope s) (memoryEvent access) := by
  obtain ⟨events, serial, replay, result, bound⟩ := serial_return (wrapperView s) c.in_view constants.in_view
  obtain ⟨out, ran, effect, accesses⟩ := scoped_return_access replay result
  exact ⟨events, out, ran, effect, bound, accesses⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
