import ImportedProofs.Secp256k1ECDH.RISCV64.Text

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1PublicKey (validScalar)
open Secp256k1LiftX (montgomeryPoint)
open Secp256k1LiftX.RISCV64 (outputPoint stackAt outputAt)

def scalarWords (s : CPU) := digestWords s.mem (s.reg 11)

structure Validated (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if validScalar (scalarWords s).value then 0x1ba#64 else 0x2ec#64)
  sp : t.reg 2 = s.reg 2 - 400#64
  status : t.reg 10 = 4#64
  key : comparisonWords t = scalarWords s
  dest : t.reg 18 = s.reg 12
  point : ∀ q, peerPoint s = some q → outputPoint (liftState s) t = montgomeryPoint q
  frame : ∀ p, ¬ (stackAt (liftState s)).Contains p → ¬ (outputAt (liftState s)).Contains p →
    t.mem.cells p = (liftState s).mem.cells p

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem Entry.validate {s u : CPU} {events : List (List Access)}
    (h : Entry s) (r : PeerReady s u) (text : Text s.pc instructions s)
    (path : Replay (images s.pc) s events u) (peer : (peerPoint s).isSome = true)
    (order : (readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order) :
    Replay (scalarImage s.pc) u (observations scalarOps u) (dispatched u) ∧
      (observations scalarOps u).length = 114 ∧ Validated s (dispatched u) ∧ (dispatched u).mem = u.mem := by
  have pc : u.pc = s.pc + 0x2c#64 := by rw [r.pc, if_pos peer]
  have ready := (text.kept path).slice 20 114 0x2c (by decide +kernel) (by decide)
  obtain ⟨run, count⟩ := scalar_replay pc ready.loaded ready.executable (h.scalarGrants r path pc)
  have checked := scalar_effect pc (r.order h pc order)
  refine ⟨run, count, ⟨?_, checked.stack.trans r.stack, checked.status, checked.scalar.trans (r.key h),
    (dispatched_output _).trans r.dest, ?_, ?_⟩, checked.memory⟩
  · rw [checked.pc, r.key h, scalarWords]
  · intro q valid
    unfold outputPoint
    rw [checked.memory]
    exact r.value q valid
  · intro p scratch result
    rw [checked.memory]
    exact r.frame p scratch result

open Secp256k1LiftX.RISCV64 (stepBound fetchRegion)

inductive ValidationTrace (s : CPU) : CPU → List (List Access) → Prop where
  | invalidPeer {u events} (invalid : peerPoint s = none) (ready : PeerReady s u)
      (trace : PeerTrace s u events) (path : Replay (images s.pc) s events u) :
      ValidationTrace s u events
  | scalar {u t events} (valid : (peerPoint s).isSome = true) (ready : PeerReady s u)
      (trace : PeerTrace s u events) (path : Replay (images s.pc) s events u)
      (check : Replay (scalarImage s.pc) u (observations scalarOps u) t)
      (checked : Validated s t) (memory : t.mem = u.mem) :
      ValidationTrace s t (events ++ observations scalarOps u)

theorem Entry.validated {s : CPU} (h : Entry s) (table : LiftTable s)
    (fetch : ∀ r, s.mem.canExec (fetchRegion (s.pc + 0x16f0#64) r).base
      (fetchRegion (s.pc + 0x16f0#64) r).bytes = true)
    (text : Text s.pc instructions s)
    (order : (readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order) :
    ∃ t events, ValidationTrace s t events ∧ events.length ≤ stepBound + 134 := by
  obtain ⟨u, before, run, ready, budget, trace⟩ := h.peer table fetch
  cases peer : peerPoint s with
  | none => exact ⟨u, before, .invalidPeer peer ready trace run, by omega⟩
  | some q =>
    have valid : (peerPoint s).isSome = true := by rw [peer]; rfl
    obtain ⟨path, steps, result, memory⟩ := h.validate ready text run valid order
    exact ⟨_, _, .scalar valid ready trace run path result memory, by rw [List.length_append, steps]; omega⟩

theorem ValidationTrace.rejected {s t : CPU} {events} (trace : ValidationTrace s t events)
    (bad : peerPoint s = none ∨ ¬ validScalar (scalarWords s).value) :
    t.pc = s.pc + 0x2ec#64 ∧ t.reg 2 = s.reg 2 - 400#64 ∧
    t.reg 10 = (if (peerPoint s).isSome then 4#64 else 5#64) := by
  cases trace with
  | invalidPeer invalid ready _ _ =>
    exact ⟨by rw [ready.pc, invalid]; rfl, ready.stack, by rw [ready.code, invalid]; rfl⟩
  | scalar valid _ _ _ _ checked _ =>
    have outside := bad.resolve_left (by intro eq; rw [eq] at valid; contradiction)
    exact ⟨by rw [checked.pc, if_neg outside], checked.sp, by rw [if_pos valid, checked.status]⟩

theorem ValidationTrace.accepted {s t : CPU} {events} (trace : ValidationTrace s t events)
    (peer : (peerPoint s).isSome = true) (valid : validScalar (scalarWords s).value) :
    t.pc = s.pc + 0x1ba#64 ∧ Validated s t := by
  cases trace with
  | invalidPeer invalid => rw [invalid] at peer; contradiction
  | scalar _ _ _ _ _ checked _ => exact ⟨by rw [checked.pc, if_pos valid], checked⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
