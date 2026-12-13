import ImportedProofs.Secp256k1Verify.ARM64.LiftEntry
import ImportedProofs.Secp256k1Decompress.ARM64.Frame
import ImportedProofs.Secp256k1LiftX.ARM64.ScheduledReturn
import ImportedProofs.Discv5MessageDecrypt.ARM64.PermissionReplay

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice)
open Secp256k1Decompress.ARM64 (serial_frame)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents frameMem)
open Discv5.MessageDecrypt.ARM64 (idle)
open Crypto.Baseline (Region CallAccess)
open Secp256k1LiftX (liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (originalTag originalX returnedPoint rejectionMemory routine_extent)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem absent {program : Arm64.Program} {pc : Word}
    (past : program.code.length ≤ (pc - program.base).toNat) : program.fetch pc = none := by
  unfold Arm64.Program.fetch Arm64.Program.readWordOff
  rw [List.drop_eq_nil_of_le past]
  split <;> try rfl
  split <;> rfl

theorem Entry.liftContinuation {s : State} (h : Entry s) (routine : Secp256k1LiftX.ARM64.Routine) :
    (Secp256k1LiftX.ARM64.images (liftState s).pc routine).fetch
      ((liftState s).readReg64 .lr) = none := by
  rw [h.liftRegisters.pc, h.liftRegisters.lr]
  apply absent
  let base := s.pc + 0x320#64
  have size := congrArg Region.bytes (routine_extent base routine)
  have address := congrArg Region.base (routine_extent base routine)
  change (Secp256k1LiftX.ARM64.images (s.pc + 0x320#64) routine).code.length = _ at size
  change (Secp256k1LiftX.ARM64.images (s.pc + 0x320#64) routine).base = _ at address
  rw [size, address]
  change _ ≤ ((s.pc + 0x40#64) - _).toNat
  unfold regionSlice Secp256k1LiftX.ARM64.linkedRegion
  have delta (a b c d : Word) : a + b - (a + c + d) = b - (c + d) := by bv_omega
  rw [delta]
  cases routine with
  | lift =>
    change 476 ≤ (0x40#64 - (0x320#64 + 0#64)).toNat
    decide +kernel
  | arithmetic op =>
    cases op with
    | mul =>
      change 872 ≤ (0x40#64 - (0x320#64 + 0xb00#64)).toNat
      decide +kernel
    | add =>
      change 92 ≤ (0x40#64 - (0x320#64 + 0xe70#64)).toNat
      decide +kernel
    | pow =>
      change 216 ≤ (0x40#64 - (0x320#64 + 0xa20#64)).toNat
      decide +kernel
    | sub =>
      change 88 ≤ (0x40#64 - (0x320#64 + 0xed0#64)).toNat
      decide +kernel

def workResult (s t : State) : Prop :=
  match liftX (originalTag (liftState s)).toNat (originalX (liftState s)) with
  | none => t.readReg64 .x0 = 5#64 ∧ rejectionMemory (liftState s) t
  | some point => t.readReg64 .x0 = 0#64 ∧ returnedPoint (liftState s) t = montgomeryPoint point

theorem Entry.liftScope {s : State} (h : Entry s) (p : Word)
    (privateByte : (Secp256k1LiftX.ARM64.wrapperScope (liftState s)).exclusive p) :
    (Crypto.HMACSHA256.regionSlice (stack s) 480 448).Contains p ∨
      (Crypto.HMACSHA256.regionSlice (stack s) 928 96).Contains p := by
  rcases privateByte with frame | point
  · exact .inl (h.liftFrame ▸ frame)
  · exact .inr (h.liftPoint ▸ point)

def hasLiftTrace (s t : State) (trace : List InstructionObservation) : Prop :=
  ∃ child, trace = (decodedEvents entryCode s ++ [instructionObservation liftCall (runDecoded entryCode s)]) ++
      child ∧
    Crypto.ARM64.Linked.LinkedSchedule (Secp256k1LiftX.ARM64.images (liftState s).pc)
      (idle (Secp256k1LiftX.ARM64.wrapperScope (liftState s))) 0 (liftState s) child t ∧
    ∀ e ∈ child, CallAccess (Secp256k1LiftX.ARM64.wrapperScope (liftState s)) (observedAccessEvent e)

structure WrapperPointers (s t : State) : Prop where
  hash : t.readReg64 .x20 = s.readReg64 .x1
  signature : t.readReg64 .x21 = s.readReg64 .x2
  output : t.readReg64 .x22 = s.readReg64 .x3
  order : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset

theorem Entry.liftReturn {s : State} (h : Entry s) :
    ∃ events t, LinkedExecution (images s.pc) s events t ∧
      events.length ≤ 120016 ∧ t.pc = s.pc + 0x40#64 ∧ t.sp = s.sp - 928#64 ∧
      t.status = .Running ∧ WrapperPointers s t ∧
      (∀ p, ¬ (Secp256k1LiftX.ARM64.wrapperScope (liftState s)).exclusive p →
        t.mem.cells p = (frameMem s 96#64).cells p) ∧ hasLiftTrace s t events ∧ workResult s t := by
  obtain ⟨events, t, scheduled, length, access, _, returned, stack, live, saved, _, result⟩ :=
    Secp256k1LiftX.ARM64.scheduled_first_return h.liftEntry h.liftContinuation (idle _) 0
  have execution := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution scheduled live
  have childRun : LinkedExecution (images s.pc) (liftState s) events t := by
    apply lift_replay
    simpa only [h.liftRegisters.pc] using execution
  have run := h.liftReplay.append childRun
  have bound : ((decodedEvents entryCode s ++
      [instructionObservation liftCall (runDecoded entryCode s)]) ++ events).length ≤ 120016 := by
    rw [List.length_append, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    change 15 + 1 + events.length ≤ 120016
    omega
  have frame p (outside : ¬ (Secp256k1LiftX.ARM64.wrapperScope (liftState s)).exclusive p) :
      t.mem.cells p = (frameMem s 96#64).cells p :=
    (serial_frame execution _ access p outside).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) h.liftRegisters.memory)
  exact ⟨_, t, run, bound, returned.trans h.liftRegisters.lr, stack.trans h.liftRegisters.stack,
    live, ⟨(saved ⟨3, by decide⟩).trans h.liftRegisters.hashPtr,
      (saved ⟨4, by decide⟩).trans h.liftRegisters.signaturePtr,
      (saved ⟨5, by decide⟩).trans h.liftRegisters.destination,
      (saved ⟨9, by decide⟩).trans h.liftRegisters.orderPtr⟩, frame, ⟨events, rfl, scheduled, access⟩, result⟩

end Discv5.Imported.Secp256k1Verify.ARM64
