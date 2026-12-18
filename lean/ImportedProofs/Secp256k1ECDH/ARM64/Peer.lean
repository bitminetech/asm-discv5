import ImportedProofs.Secp256k1ECDH.ARM64.LiftReturn
import ImportedProofs.Secp256k1Decompress.Reference

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Secp256k1Decompress (readCoordinate)

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.P256.PointLoad (read_be_limbs_on)
open Crypto.Kzg.FrFromDigest (digest_words_value digestValue digestAt)
open Secp256k1LiftX.ARM64 (originalTag originalX)

def inputTag (s : State) : Nat := (s.mem.read8 (s.readReg64 .x0)).toNat

def inputX (s : State) : Nat :=
  readCoordinate (AES128GHASH.RV64.octets s.mem (s.readReg64 .x0 + 1#64) 32)

theorem Entry.liftTag {s : State} (h : Entry s) :
    (originalTag (liftState s)).toNat = inputTag s := by
  unfold originalTag inputTag
  rw [h.liftRegisters.peer]
  have inside : (input s).Contains (s.readReg64 .x0) := by
    simpa only [input, BitVec.add_zero] using
      caller_region_contains_offset (input s) h.inputGrant.valid 0 (by change 0 < 33; decide)
  have same := h.liftMemoryOutsideStack (s.readReg64 .x0) (fun hs => h.stackInput _ ⟨hs, inside⟩)
  unfold Arm64.Memory.read8
  rw [same]

theorem Entry.liftCoordinate {s : State} (h : Entry s) :
    originalX (liftState s) = inputX s := by
  have same p (hp : (input s).Contains p) : (liftState s).mem.cells p = s.mem.cells p :=
    h.liftMemoryOutsideStack p (fun hs => h.stackInput p ⟨hs, hp⟩)
  have limb := read_be_limbs_on h.inputGrant.valid same 1 (by change 1 + 32 ≤ 33; decide)
  unfold originalX inputX
  rw [h.liftRegisters.peer]
  change (Crypto.Kzg.FrFromDigest.digestWords _ ((input s).base + BitVec.ofNat 64 1)).value = _
  rw [limb, digest_words_value]
  simp only [digestValue, digestAt, Vector.toList_mk, EthLib.Base.ByteOrder.ofBE_eq_foldl,
    readCoordinate]
  rfl

open Crypto.ARM64.Linked (LinkedExecution Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Secp256k1LiftX (liftX montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint wrapperScope)

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

def peerPoint (s : State) := liftX (inputTag s) (inputX s)

structure PeerReady (s u : State) : Prop where
  pc : u.pc = s.pc + (if (peerPoint s).isSome then 0x3c#64 else 0xec#64)
  live : u.status = .Running
  stack : u.sp = s.sp - 384#64
  scalar : u.readReg64 .x19 = s.readReg64 .x1
  dest : u.readReg64 .x20 = s.readReg64 .x2
  code : u.readReg64 .x0 = if (peerPoint s).isSome then 0#64 else 5#64
  value : ∀ q, peerPoint s = some q → returnedPoint (liftState s) u = montgomeryPoint q
  frame : ∀ p, ¬ (wrapperScope (liftState s)).exclusive p →
    u.mem.cells p = (frameMem s 96#64).cells p

def PeerTrace (s u : State) (trace : List InstructionObservation) : Prop :=
  ∃ t before, t.pc = s.pc + 0x38#64 ∧ t.status = .Running ∧
    LinkedExecution (images s.pc) s trace u ∧ hasLiftTrace s t before ∧ trace = before ++ [instructionObservation rejectGate t] ∧
    u = execute rejectGate t

private theorem ready {s t : State} (h : Entry s) (pc : t.pc = s.pc + 0x38#64)
    (sp : t.sp = s.sp - 384#64) (live : t.status = .Running)
    (key : t.readReg64 .x19 = s.readReg64 .x1) (dest : t.readReg64 .x20 = s.readReg64 .x2)
    (frame : ∀ p, ¬ (wrapperScope (liftState s)).exclusive p →
      t.mem.cells p = (frameMem s 96#64).cells p) (value : workResult s t) :
    PeerReady s (execute rejectGate t) := by
  unfold workResult at value
  rw [h.liftTag, h.liftCoordinate] at value
  rw [reject_step]
  cases valid : peerPoint s with
  | none =>
    unfold peerPoint at valid
    rw [valid] at value
    have bad : t.readReg64 .x0 = 5#64 := value.1
    rw [if_neg (by rw [bad]; decide)]
    refine ⟨?_, live, sp, key, dest, ?_, ?_, frame⟩
    · change t.pc + 0xb4#64 = _
      simp [peerPoint, valid, pc, BitVec.add_assoc]
    · simpa only [peerPoint, valid, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using bad
    · simp [peerPoint, valid]
  | some q =>
    unfold peerPoint at valid
    rw [valid] at value
    have good : t.readReg64 .x0 = 0#64 := value.1
    rw [if_pos good]
    refine ⟨?_, live, sp, key, dest, ?_, ?_, frame⟩
    · change t.pc + 4#64 = _
      simp [peerPoint, valid, pc, BitVec.add_assoc]
    · simpa only [peerPoint, valid, Option.isSome_some, ↓reduceIte] using good
    · intro r eq
      rw [peerPoint, valid] at eq
      cases eq
      exact value.2

theorem Entry.peer {s : State} (h : Entry s) :
    ∃ u events, LinkedExecution (images s.pc) s events u ∧ PeerReady s u ∧
      events.length ≤ 120015 ∧ PeerTrace s u events := by
  obtain ⟨before, t, path, bound, pc, sp, live, key, dest, frame, trace, value⟩ := h.liftReturn
  have branch := rejectGate_replay pc (path.keeps_code (h.code .wrapper)) live
  exact ⟨_, _, path.append branch, ready h pc sp live key dest frame value,
    by rw [List.length_append, List.length_singleton]; omega, t, before, pc, live, path.append branch, trace, rfl, rfl⟩

end Discv5.Imported.Secp256k1ECDH.ARM64
