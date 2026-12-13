import ImportedProofs.Secp256k1Decompress.ARM64.Accept

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Secp256k1LiftX (liftX)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def coordinateAt (m : Arm64.Memory) (base : Word) : List UInt8 :=
  List.ofFn fun i : Fin 32 => UInt8.ofBitVec (m.read8 (base + BitVec.ofNat 64 i.val))

def outputAt (s t : State) : List UInt8 :=
  coordinateAt t.mem (output s).base ++ coordinateAt t.mem ((output s).base + 32#64)

private theorem coordinateAt_value (m : Arm64.Memory) (base : Word) (value : Nat)
    (exactBytes : ∀ i : Fin 32, m.read8 (base + BitVec.ofNat 64 i.val) =
      BitVec.ofNat 8 (value >>> (8 * (31 - i.val)))) :
    coordinateAt m base = coordinateBytes value := by
  apply List.ext_getElem
  · simp [coordinateAt, coordinateBytes]
  · intro i left right
    have small : i < 32 := by simpa only [coordinateAt, List.length_ofFn] using left
    simp only [coordinateAt, coordinateBytes, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [exactBytes ⟨i, small⟩]
    rfl

structure SerialResult (s out : State) : Prop where
  running : out.status = .Running
  stackRestored : out.sp = s.sp
  continuation : out.pc = s.readReg64 .lr
  preserved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  returnedStatus : out.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputTag s) (inputX s)))
  outside : ∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p
  result : match reference (inputTag s) (inputX s) with
    | some bytes => outputAt s out = bytes
    | none => ∀ p, (output s).Contains p → out.mem.cells p = s.mem.cells p

def hasSerialTrace (s out : State) (trace : List InstructionObservation) : Prop :=
  match liftX (inputTag s) (inputX s) with
  | none => hasRejectedTrace s out trace
  | some _ => hasAcceptedTrace s out trace

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem Entry.serial {s : State} (h : Entry s)
    (inverseExponent : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Secp256k1PointAffine.inverseExponent) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧
      events.length ≤ 236715 ∧ SerialResult s out ∧ hasSerialTrace s out events := by
  cases outcome : liftX (inputTag s) (inputX s) with
  | none =>
    obtain ⟨events, out, run, traced, steps, pc, live, sp, statusReg, saved, frame⟩ := h.reject outcome
    have ref : reference (inputTag s) (inputX s) = none := by simp [reference, outcome]
    refine ⟨events, out, run, by omega, ⟨live, sp, pc, saved, ?_, ?_, ?_⟩, ?_⟩
    · rw [ref]
      exact statusReg
    · exact fun p outside _ => frame p outside
    · rw [ref]
      exact fun p hit => frame p (fun inside => h.stackOutput p ⟨inside, hit⟩)
    · simpa only [hasSerialTrace, outcome] using traced
  | some point =>
    obtain ⟨events, out, run, traced, steps, live, sp, pc, statusReg, saved, x, y, frame⟩ :=
      h.accept outcome inverseExponent
    have ref : reference (inputTag s) (inputX s) =
        some (coordinateBytes point.x ++ coordinateBytes point.y) := by simp [reference, outcome]
    refine ⟨events, out, run, steps, ⟨live, sp, pc, saved, ?_, frame, ?_⟩, ?_⟩
    · rw [ref]
      exact statusReg
    · rw [ref]
      unfold outputAt
      rw [coordinateAt_value _ _ _ x, coordinateAt_value _ _ _ y]
    · simpa only [hasSerialTrace, outcome] using traced

private theorem events_before_target {base target : Word} {s t : State}
    {events : List InstructionObservation} (run : LinkedExecution (images base) s events t)
    (outside : ∀ r, (images base r).fetch target = none) :
    ∀ event ∈ events, event.pc ≠ target := by
  induction run with
  | nil => simp
  | @step start final op routine rest allowed live checked loaded tail ih =>
    intro event member
    rcases List.mem_cons.mp member with first | later
    · subst event
      intro atTarget
      change start.pc = target at atTarget
      rw [atTarget, outside routine] at checked
      contradiction
    · exact ih event later

theorem Entry.serial_first_return {s : State} (h : Entry s)
    (inverseExponent : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Secp256k1PointAffine.inverseExponent)
    (outside : ∀ r, (images s.pc r).fetch (s.readReg64 .lr) = none) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 236715 ∧
      SerialResult s out ∧ hasSerialTrace s out events ∧ ∀ event ∈ events, event.pc ≠ s.readReg64 .lr := by
  obtain ⟨events, out, run, steps, result, traced⟩ := h.serial inverseExponent
  exact ⟨events, out, run, steps, result, traced, events_before_target run outside⟩

end Discv5.Imported.Secp256k1Decompress.ARM64
