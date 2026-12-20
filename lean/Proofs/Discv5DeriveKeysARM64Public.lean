import Proofs.Discv5DeriveKeysARM64PublicInputs
import Proofs.Discv5DeriveKeysARM64Sequence

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

variable {t : State}

theorem Public.hashBase (p : Public s t) (layout : LinkLayout) :
    hmacBase layout s = hmacBase layout t := by
  unfold hmacBase
  rw [p.pc]

theorem Sequence.publicECDH {l : Resources layout s} {k : Resources layout t}
    (one : Sequence l u) (two : Sequence k v) (p : Public s t) :
    one.ecdhEvents = two.ecdhEvents ∧ ecdhStatus (inputs s) = ecdhStatus (inputs t) := by
  have first := l.opened.dispatch l.geometry layout
  have second := k.opened.dispatch k.geometry layout
  have same : ecdhBase layout s = ecdhBase layout t := by
    unfold ecdhBase
    rw [p.pc]
  constructor
  · have right := two.ecdh
    unfold AtReturn at right
    rw [← same] at right
    exact Supplier.ARM64.paired_returns one.ecdh.entry right.entry one.ecdh.boundary
      right.boundary first second l.geometry k.geometry p one.ecdh.run one.ecdh.result
      right.run right.result
  · have verdict := p.disclosure.scalar (l.toAdmitted.resume one.ecdh).result
      (k.toAdmitted.resume two.ecdh).result
    have eq : (inputs s).lift = (inputs t).lift := by simp [Input.lift, p.disclosure.peer]
    rw [ecdhStatus, ecdhStatus, ← eq]
    by_cases good : (inputs s).lift.isSome = true
    · simp only [if_pos good, verdict good]
    · rw [if_neg good, if_neg good]

end Discv5.DeriveKeys.ARM64
