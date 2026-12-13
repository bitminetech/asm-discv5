import ImportedProofs.Secp256k1Decompress.ARM64.Reject
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline (BorrowScope)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents saveCode save_code_events)

private def readOnly (op : Instr) : Bool :=
  match op with
  | .str .. | .stp .. => false
  | _ => true

private theorem instruction_never_writes {op : Instr} (checked : readOnly op = true)
    (s : State) (p : Word) : ¬ (observedAccessEvent (instructionObservation op s)).writes p := by
  cases op <;> simp only [readOnly, Bool.false_eq_true] at checked
  all_goals simp [observedAccessEvent, instructionObservation, dataAccesses]

private theorem trace_never_writes (ops : List Instr) (s : State) (checked : ops.all readOnly = true) :
    ∀ e ∈ decodedEvents ops s, ∀ p, ¬ (observedAccessEvent e).writes p := by
  induction ops generalizing s with
  | nil => simp [decodedEvents]
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    intro e member p
    rcases List.mem_cons.mp member with rfl | later
    · exact instruction_never_writes checked.1 s p
    · exact ih _ checked.2 e later p

set_option linter.unusedSimpArgs false in
private theorem saveAccessInside (pc sp : Word) (e : InstructionObservation)
    (event : e ∈ frameEnterEvents pc sp 96#64) (a : DataAccess) (member : a ∈ e.accesses) :
    ∃ off : Nat, off + a.bytes ≤ 96 ∧ a.address = sp - 96#64 + BitVec.ofNat 64 off := by
  have all : a ∈ (frameEnterEvents pc sp 96#64).flatMap InstructionObservation.accesses :=
    List.mem_flatMap.mpr ⟨e, event, member⟩
  let b := sp - 96#64
  change a ∈ [⟨true, b, 8⟩, ⟨true, b + 8#64, 8⟩,
    ⟨true, b + 16#64, 8⟩, ⟨true, b + 16#64 + 8#64, 8⟩,
    ⟨true, b + 32#64, 8⟩, ⟨true, b + 32#64 + 8#64, 8⟩,
    ⟨true, b + 48#64, 8⟩, ⟨true, b + 48#64 + 8#64, 8⟩,
    ⟨true, b + 64#64, 8⟩, ⟨true, b + 64#64 + 8#64, 8⟩,
    ⟨true, b + 80#64, 8⟩, ⟨true, b + 80#64 + 8#64, 8⟩] at all
  simp only [List.mem_cons, List.not_mem_nil, or_false] at all
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, (by decide : 0 + 8 ≤ 96), (BitVec.add_zero _).symm⟩
  · exact ⟨8, (by decide : 8 + 8 ≤ 96), rfl⟩
  · exact ⟨16, (by decide : 16 + 8 ≤ 96), rfl⟩
  · exact ⟨24, (by decide : 24 + 8 ≤ 96), by rw [BitVec.add_assoc]; rfl⟩
  · exact ⟨32, (by decide : 32 + 8 ≤ 96), rfl⟩
  · exact ⟨40, (by decide : 40 + 8 ≤ 96), by rw [BitVec.add_assoc]; rfl⟩
  · exact ⟨48, (by decide : 48 + 8 ≤ 96), rfl⟩
  · exact ⟨56, (by decide : 56 + 8 ≤ 96), by rw [BitVec.add_assoc]; rfl⟩
  · exact ⟨64, (by decide : 64 + 8 ≤ 96), rfl⟩
  · exact ⟨72, (by decide : 72 + 8 ≤ 96), by rw [BitVec.add_assoc]; rfl⟩
  · exact ⟨80, (by decide : 80 + 8 ≤ 96), rfl⟩
  · exact ⟨88, (by decide : 88 + 8 ≤ 96), by rw [BitVec.add_assoc]; rfl⟩

private theorem Entry.entryWritesStack {s : State} (h : Entry s)
    (event : InstructionObservation) (e : event ∈ decodedEvents entry s)
    (p : Word) (written : (observedAccessEvent event).writes p) : (stack s).Contains p := by
  have gs := h.saveAccess
  have events := save_code_events s 96#64 gs.aligned gs.frameAligned gs.saved
  change event ∈ decodedEvents (saveCode 96#64 ++ setup) s at e
  rw [decodedEvents_append, events, List.mem_append] at e
  rcases e with save | setupDone
  · obtain ⟨a, access, _, byte, bound, rfl⟩ := written
    obtain ⟨off, fits, address⟩ := saveAccessInside s.pc s.sp event save a access
    have extent : (spilled s).Valid :=
      Crypto.HMACSHA256.stackRegion_valid _ _ (by have := h.stackSize; omega)
    have stored : (spilled s).Contains (a.address + BitVec.ofNat 64 byte) := by
      rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ extent _ (by change off + byte < 96; omega)
    exact h.spillInside _ stored
  · exact False.elim (trace_never_writes setup _ (by decide +kernel) event setupDone p written)

theorem Entry.rejectWritesStack {s out : State} {trace : List InstructionObservation}
    (h : Entry s) (shape : hasRejectedTrace s out trace) (event : InstructionObservation)
    (e : event ∈ trace) (p : Word) (written : (observedAccessEvent event).writes p) :
    (stack s).Contains p := by
  obtain ⟨t, frontTrace, dispatched, traceEq, _, _, _, _, _⟩ := shape
  rw [traceEq, List.mem_append] at e
  rcases e with earlier | later
  · obtain ⟨before, lifted, lift, prefixEq, _, _, _, _⟩ := dispatched
    rw [prefixEq, List.mem_append, List.mem_singleton] at earlier
    rcases earlier with internal | rfl
    · obtain ⟨child, liftedEq, _, access⟩ := lift
      rw [liftedEq, List.mem_append, List.mem_append, List.mem_singleton] at internal
      rcases internal with (entry | rfl) | childStep
      · exact h.entryWritesStack event entry p written
      · exact False.elim (instruction_never_writes (op := liftCall) (by decide) _ p written)
      · obtain frame | point := h.liftScope p ((access event childStep).2.1 p written)
        · exact Crypto.HMACSHA256.regionSlice_inside _ 0 448 h.stackGrant.toReadable.valid
            (by change 0 + 448 ≤ 704; decide) p frame
        · exact Crypto.HMACSHA256.regionSlice_inside _ 448 96 h.stackGrant.toReadable.valid
            (by change 448 + 96 ≤ 704; decide) p point
    · exact False.elim (instruction_never_writes (op := rejectGate) (by decide) _ p written)
  · exact False.elim (trace_never_writes leave t (by decide +kernel) event later p written)

theorem scheduled_preserves_cells {R : Type} {programs : R → Arm64.Program} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {s out : State} {tick : Nat}
    {events : List InstructionObservation} (run : LinkedSchedule programs env tick s events out)
    (p : Word) (held : scope.protected p)
    (untouched : ∀ e ∈ events, ¬ (observedAccessEvent e).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step i s t op r rest allowed _ _ _ _ _ later ih =>
    have advance := env.cells i s trivial p held
    have step := Discv5.MessageDecrypt.ARM64.operation_keeps_other_cells allowed (env.advance i s) p
      (untouched _ List.mem_cons_self)
    exact (ih (fun e h => untouched e (List.mem_cons_of_mem _ h))).trans (step.trans advance.symm)

end Discv5.Imported.Secp256k1Decompress.ARM64
