import ImportedProofs.Secp256k1ECDH.ARM64.ScalarGrant

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PublicKey (validScalar)

inductive ValidationTrace (s : State) : State → List InstructionObservation → Prop where
  | invalidPeer {u events} (invalid : peerPoint s = none) (ready : PeerReady s u)
      (trace : PeerTrace s u events) : ValidationTrace s u events
  | scalar {u t events} (valid : (peerPoint s).isSome = true) (ready : PeerReady s u)
      (trace : PeerTrace s u events) (checked : Validated s t) (memory : t.mem = u.mem) :
      ValidationTrace s t (events ++ scalarEvents u)

theorem Entry.validated {s : State} (h : Entry s)
    (order : readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset) = orderLimbs) :
    ∃ t events, LinkedExecution (images s.pc) s events t ∧ ValidationTrace s t events ∧
      events.length ≤ 120034 := by
  obtain ⟨u, before, run, ready, budget, trace⟩ := h.peer
  cases peer : peerPoint s with
  | none => exact ⟨u, before, run, .invalidPeer peer ready trace, by omega⟩
  | some q =>
    have valid : (peerPoint s).isSome = true := by rw [peer]; rfl
    obtain ⟨t, path, steps, result, memory⟩ := h.validate ready run valid order
    exact ⟨t, _, path, .scalar valid ready trace result memory, by rw [List.length_append, steps]; omega⟩

theorem ValidationTrace.rejected {s t : State} {events} (trace : ValidationTrace s t events)
    (bad : peerPoint s = none ∨ ¬ validScalar (scalarWords s).value) :
    t.pc = s.pc + 0xec#64 ∧ t.status = .Running ∧ t.sp = s.sp - 384#64 ∧
    t.readReg64 .x0 = (if (peerPoint s).isSome then 4#64 else 5#64) := by
  cases trace with
  | invalidPeer invalid ready _ =>
    exact ⟨by rw [ready.pc, invalid]; rfl, ready.live, ready.stack, by rw [ready.code, invalid]; rfl⟩
  | scalar valid _ _ checked _ =>
    have outside := bad.resolve_left (by intro eq; rw [eq] at valid; contradiction)
    exact ⟨by rw [checked.pc, if_neg outside], checked.active, checked.sp, by rw [if_pos valid, checked.status]⟩

theorem ValidationTrace.accepted {s t : State} {events} (trace : ValidationTrace s t events)
    (peer : (peerPoint s).isSome = true) (valid : validScalar (scalarWords s).value) :
    t.pc = s.pc + 0x88#64 ∧ Validated s t := by
  cases trace with
  | invalidPeer invalid => rw [invalid] at peer; contradiction
  | scalar _ _ _ checked _ => exact ⟨by rw [checked.pc, if_pos valid], checked⟩

end Discv5.Imported.Secp256k1ECDH.ARM64
