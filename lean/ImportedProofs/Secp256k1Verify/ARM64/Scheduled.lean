import ImportedProofs.Secp256k1Verify.ARM64.View
import ImportedProofs.Secp256k1Verify.ARM64.Serial
import ImportedProofs.Secp256k1Verify.ARM64.Platform
import ImportedProofs.Secp256k1Verify.ARM64.RejectAccess
import ImportedProofs.Secp256k1Decompress.ARM64.RejectAccess

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_byte)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)
open Secp256k1Decompress.ARM64 (scheduled_preserves_cells)
open Secp256k1LiftX (liftX)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def outputAt (initial out : State) : List UInt8 :=
  List.ofFn fun i : Fin 8 => UInt8.ofNat (out.mem.read8 (initial.readReg64 .x3 + BitVec.ofNat 64 i.val)).toNat

theorem outputAt_word {s t : State} (value : Bool)
    (word : t.mem.read64 (s.readReg64 .x3) = if value then 1#64 else 0#64) :
    outputAt s t = (if value then 1 else 0) :: List.replicate 7 0 := by
  apply List.ext_getElem
  · simp [outputAt]
  · intro i hi _
    have fit : i < 8 := by simpa only [outputAt, List.length_ofFn] using hi
    have byte := (read64_byte t.mem (s.readReg64 .x3) ⟨i, fit⟩).symm
    rw [word] at byte
    simp only [outputAt, List.getElem_ofFn, byte]
    cases value <;> interval_cases i <;> rfl

private theorem projectedReg {a b : State} (same : CPUProjection a = CPUProjection b)
    (r : Arm64.Reg) : a.readReg64 r = b.readReg64 r := by
  simpa only [projection_read64] using congrArg (fun s : State => s.readReg64 r) same

def ReturnsReference (s t : State) : Prop :=
  match reference (entryInput s) with
  | .invalidKey => ∀ p, (output s).Contains p → t.mem.cells p = s.mem.cells p
  | .checked _ => (reference (entryInput s)).output = some (outputAt s t)

structure ScheduledResult (s out : State) : Prop where
  running : out.status = .Running
  stackRestored : out.sp = s.sp
  continuation : out.pc = s.readReg64 .lr
  preserved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : SystemFrame s out
  returnedStatus : out.readReg64 .x0 = BitVec.ofNat 64 (reference (entryInput s)).status
  sharedFrame : ∀ p, (scope s).protected p → ¬ (scope s).exclusive p → out.mem.cells p = s.mem.cells p
  result : ReturnsReference s out

private theorem outputWord_transport {s : State} (h : Entry s) {a b : State}
    (same : PermissionRefines (scope s).protected a.mem b.mem) :
    a.mem.read64 (s.readReg64 .x3) = b.mem.read64 (s.readReg64 .x3) := by
  apply readSized_octets_eq _ _ _ .X64 false
  intro i fits
  exact same.octets _ (.inr (.inr (caller_region_contains_offset (output s) h.outputGrant.toReadable.valid i fits)))

private theorem referenceView (s : State) : reference (entryInput (view s)) = reference (entryInput s) := rfl

theorem Entry.schedule_serial {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) (view s) events t) (result : Returned (view s) t (reference (entryInput s)))
    (noWrite : reference (entryInput s) = .invalidKey → ∀ p, (output s).Contains p →
      ∀ e ∈ events, ¬ (observedAccessEvent e).writes p)
    (env : BorrowEnvironment (scope s) (fun _ => True)) (tick : Nat) :
    ∃ out, LinkedSchedule (images s.pc) env tick s events out ∧ ScheduledResult s out := by
  have projection : CPUProjection (view s) = CPUProjection s := scoped_state_cpu (scope s) s
  have self : ChildBorrow (scope s) (scope s) := ⟨fun _ held => held, fun _ held => held⟩
  have platform := serial_platform run
  obtain ⟨out, scheduled, cpu, permissions, frame⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined run self env
      (view_permissions s) tick s projection h.view_refines
  have system : SystemFrame s (view s) := (RegisterFrame.refl _ s).of_projection projection.symm
  have platform : SystemFrame s out := (system.trans platform).of_projection cpu
  have kept (i : Fin 12) : out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) :=
    ((projectedReg cpu _).symm.trans (result.abiSaved i)).trans (projectedReg projection _)
  have sp := congrArg State.sp cpu
  simp only [projection_sp] at sp
  refine ⟨out, scheduled, ⟨(congrArg State.status cpu).symm.trans result.live,
    sp.symm.trans result.stackRestored, (congrArg State.pc cpu).symm.trans result.continuation,
    kept, platform, (projectedReg cpu _).symm.trans result.status, frame, ?_⟩⟩
  cases specification : reference (entryInput s) with
  | invalidKey =>
    unfold ReturnsReference
    rw [specification]
    intro p hp
    exact scheduled_preserves_cells scheduled p (.inr (.inr hp)) (fun e he => noWrite specification p hp e he)
  | checked value =>
    unfold ReturnsReference
    rw [specification]
    change some ((if value then 1 else 0) :: List.replicate 7 0) = some (outputAt s out)
    have checked : Returned (view s) t (.checked value) := specification ▸ result
    have word := checked.resultWord
    exact congrArg some (outputAt_word value ((outputWord_transport h permissions).symm.trans word)).symm

theorem eventsBefore {base target : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (images base) s events t)
    (outside : ∀ routine, (images base routine).fetch target = none) :
    ∀ event ∈ events, event.pc ≠ target := by
  induction run with
  | nil => simp
  | @step start finish op routine rest allowed live checked fetched tail ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · intro atTarget
      change start.pc = target at atTarget
      rw [atTarget, outside routine] at checked
      contradiction
    · exact ih event later

theorem Entry.peerReturn {s : State} (h : Entry s) (curve : CurveConstants s) :
    ∃ events : List InstructionObservation, events.length ≤ instructionBound ∧
      (∀ event ∈ events, event.pc ≠ s.readReg64 .lr) ∧
      (∀ event ∈ events, CallAccess (scope s) (observedAccessEvent event)) ∧
      ∀ (env : BorrowEnvironment (scope s) (fun _ => True)) (tick : Nat),
        ∃ out, LinkedSchedule (images s.pc) env tick s events out ∧ ScheduledResult s out := by
  have hView := h.admitView
  cases key : liftX (inputTag (view s)) (inputX (view s)) with
  | none =>
    obtain ⟨events, out, run, traced, bound, pc, live, stack, status, saves, cells⟩ := hView.reject key
    have ref : reference (entryInput s) = .invalidKey := by
      rw [← referenceView s]
      simp only [entryInput, reference, key]
    have result : Returned (view s) out (reference (entryInput s)) := by
      rw [ref]
      refine ⟨pc, live, stack, status, saves, ?_, fun p hs _ => cells p hs⟩
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro i
      apply cells
      intro onStack
      have inOutput := caller_region_contains_offset (output (view s)) hView.outputGrant.toReadable.valid i.val
        (by change i.val < 8; exact i.isLt)
      exact hView.stackOutput _ ⟨onStack, inOutput⟩
    exact ⟨events, bound.trans (by decide +kernel),
      eventsBefore run h.continuationUnfetched, run.borrowed_accesses (view_permissions s),
      h.schedule_serial run result (fun _ p hp e he write => h.stackOutput p ⟨hView.rejectWritesStack traced e he p write, hp⟩)⟩
  | some p =>
    obtain ⟨events, out, run, bound, value⟩ := hView.serial curve.view
    rw [referenceView] at value
    have ref : reference (entryInput s) ≠ .invalidKey := by
      rw [← referenceView s]
      simp only [entryInput, reference, key, ne_eq, reduceCtorEq, not_false_eq_true]
    exact ⟨events, bound, eventsBefore run h.continuationUnfetched,
      run.borrowed_accesses (view_permissions s),
      h.schedule_serial run value (fun impossible => (ref impossible).elim)⟩

theorem Entry.scheduledReturn {s : State} (h : Entry s) (curve : CurveConstants s)
    (environment : BorrowEnvironment (scope s) (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ events out, LinkedSchedule (images s.pc) environment tick s events out ∧
      events.length ≤ instructionBound ∧ ScheduledResult s out ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess (scope s) (observedAccessEvent e)) ∧
      ScalarSchedule (base := s.pc) environment tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  obtain ⟨events, count, first, accessed, scheduled⟩ := h.peerReturn curve
  obtain ⟨out, run, value⟩ := scheduled environment tick
  exact ⟨events, out, run, count, value, first, accessed, liftScalarSchedule run fpcr⟩

end Discv5.Imported.Secp256k1Verify.ARM64
