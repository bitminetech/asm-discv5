import ImportedProofs.Secp256k1Sign.WhoInclude
import ImportedProofs.Secp256k1Sign.WhoLocalFrame

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (write64_cells_outside)
open SendMessage (Within offset_within)

variable {i : Input} {m : Memory} {q : Address}

theorem marked_frame (valid : i.layout.Valid i.send) (off : ¬held i q) :
    (markedRecord i m).cells q = m.cells q := by
  apply write64_cells_outside
  apply held_delta off
  intro b hb
  apply record_grant valid
  refine ⟨2,by decide,b,hb,?_⟩
  change i.layout.header.base + 216 + _ = i.layout.header.base + 200 + 16 + _
  rw [BitVec.add_assoc i.layout.header.base 200]
  rfl

theorem record_away (valid : i.layout.Valid i.send) (input : i.Valid)
    (off : ¬held i q) (n : Nat) (hn : n < recordSize i) :
    q ≠ (recordTarget i).base + BitVec.ofNat 64 n := by
  intro eq
  apply off
  rw [eq]
  exact .inr (record_target_byte valid input n hn).2

end Discv5.OnWhoareyou
