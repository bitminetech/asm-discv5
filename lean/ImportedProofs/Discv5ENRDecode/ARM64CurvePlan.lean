import ImportedProofs.Discv5ENRDecode.ARM64CurveCall

namespace Discv5.ENRDecode.ARM64.Curve

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.LiftX Crypto.Secp256k1.LiftX.ARM64

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {b : BitVec 64} {s u v : State} {paint : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation} {i : CallIndex}

def readSlots : Action → List Slot
  | .call j => (plan j).left :: (match (plan j).right with | .slot q => [q] | _ => [])
  | .block .root _ => [.temporary,.rightSide]
  | .block (.copy true) _ => [.localY]
  | .block .parity _ => [.temporary]
  | _ => []

def writeSlots : Action → List Slot
  | .call j => [(plan j).result]
  | .block (.init one) _ => [initSlot one]
  | .block (.copy y) _ => [if y then .pointY else .pointZ]
  | _ => []

def checked : List Slot → List Action → Bool
  | _, [] => true
  | held, a :: rest => (readSlots a).all (fun q => decide (q ∈ held)) &&
      checked (writeSlots a ++ held) rest

def finishSlots : List Slot → List Action → List Slot
  | held, [] => held
  | held, a :: rest => finishSlots (writeSlots a ++ held) rest

theorem checked_actions (valid keep : Bool) :
    checked [.localX] (actions valid keep) = true := by
  cases valid <;> cases keep <;> decide +kernel

theorem point_slots (keep : Bool) :
    let held := finishSlots [.localX] (actions true keep)
    Slot.pointX ∈ held ∧ Slot.pointY ∈ held ∧ Slot.pointZ ∈ held := by
  cases keep <;> decide +kernel

structure Supply (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (b : BitVec 64) (s : State) (held : List Slot) : Prop where
  haveSlot : ∀ q ∈ held, Span paint known s q
  table : availableSpan paint known (modulusTable b).base 104
  seven : availableSpan paint known (sevenTable b).base 32
  exponent : availableSpan paint known (exponentTable b).base 32

variable {held : List Slot}

theorem Supply.advance {added : List Slot} (h : Supply paint known b s held)
    (put : ∀ q ∈ added, Span paint (after known es) s q) :
    Supply paint (after known es) b s (added ++ held) := by
  refine ⟨?_,availableSpan_after h.table _,availableSpan_after h.seven _,
    availableSpan_after h.exponent _⟩
  intro q hit
  exact (List.mem_append.mp hit).elim (put q) (fun old => availableSpan_after (h.haveSlot q old) _)

theorem take_span {p : BitVec 64} {n : Nat} (span : availableSpan paint known p n)
    (off len : Nat) (ok : off + len ≤ n) : availableSpan paint known (p + BitVec.ofNat 64 off) len := by
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact span (off + j) (by omega)

theorem Supply.call (h : Supply paint known b s held)
    (ready : ∀ q ∈ readSlots (.call i), q ∈ held)
    (path : CallEvents b s i es) :
    ReplayReady paint known (es.map observationAccesses) ∧
    Supply paint (after known es) b s (writeSlots (.call i) ++ held) := by
  have args : Arguments paint known b s i := by
    refine ⟨h.haveSlot _ (ready _ List.mem_cons_self),?_,fun j hj => h.table j (by omega)⟩
    cases eq : (plan i).right with
    | slot q => exact h.haveSlot q (ready q (by simp [readSlots,eq]))
    | encoding => exact take_span h.table 72 32 (by decide)
    | seven => exact h.seven
    | exponent => exact h.exponent
  obtain ⟨ok,wrote⟩ := call_access args path
  refine ⟨ok,h.advance ?_⟩
  intro q hit
  exact (List.mem_singleton.mp hit).symm ▸ wrote

end Discv5.ENRDecode.ARM64.Curve
