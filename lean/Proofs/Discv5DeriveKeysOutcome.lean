import Proofs.Discv5DeriveKeysInputs
import Proofs.Discv5DeriveKeysPublication

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open AES128GHASH.RV64 (octets)

/-- On failure the whole destination is preserved. Successful calls have
one 32-byte output with the session key encoding from the pinned reference. -/
structure Outcome (b : Buffers) (frame : Region) (m n : Memory) (code : Address) : Prop where
  result : code = BitVec.ofNat 64 (status (reference (b.input m)))
  bytes : ∀ data, (reference (b.input m)).map encode = some data →
    octets n b.keys 32 = data.data.toList
  outside : ∀ a, ¬ frame.Contains a → (code = 0 → ¬ b.output.Contains a) →
    n.cells a = m.cells a

variable {b : Buffers} {frame : Region} {m n : Memory} {code : Address}

theorem Outcome.rejected (failed : (reference (b.input m)).map encode = none)
    (two : code = 2) (kept : ∀ a, ¬ frame.Contains a → n.cells a = m.cells a) :
    Outcome b frame m n code := by
  have absent : reference (b.input m) = none := Option.map_eq_none_iff.mp failed
  refine ⟨?_, ?_, fun a away _ => kept a away⟩
  · rw [absent]; exact two
  · intro data ok; rw [failed] at ok; contradiction

theorem Outcome.published {p : Address} {secret : ByteArray}
    (h : b.Valid frame)
    (answer : (reference (b.input m)).map encode = some (material (b.input m) secret))
    (zero : code = 0)
    (payload : octets n (p + 720#64) 32 = (material (b.input m) secret).data.toList)
    (kept : ∀ a, ¬ frame.Contains a → n.cells a = m.cells a) :
    Outcome b frame m (publish n p b.keys) code := by
  refine ⟨?_, ?_, ?_⟩
  · cases eq : reference (b.input m) with
    | none => rw [eq] at answer; contradiction
    | some _ => exact zero
  · intro data ok
    rw [answer] at ok
    rw [← Option.some.inj ok, publish_bytes]
    exact payload
  · intro a away outside
    exact (publish_outside n p b.keys a (caller_outside_delta _ h.keys a (outside zero))).trans
      (kept a away)

theorem Outcome.reads (h : Outcome b frame m n code) (valid : b.Valid frame) :
    Reads n b (b.input m) :=
  (b.reads m).keep valid (fun a away separate => h.outside a away (fun _ => separate))

end Discv5.DeriveKeys
