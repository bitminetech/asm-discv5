import ImportedProofs.Secp256k1Sign.WhoCarry

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)
open SendMessage (Within Changes)

set_option maxHeartbeats 800000
set_option maxRecDepth 20000
attribute [local irreducible] publicKey ephemeral

/-- The returned compressed point is used only on success. The caller also
    needs the scalar, request, identity and challenge across this call. -/
def Generated (i : Input) (m n : Memory) (rc : Address) : Prop :=
  KeyOutcome i rc (compressedAt n (pointArea i).base) ∧
    Changes (held i) m n (pointArea i).Contains

variable {i : Input} {j : Nat} {m n t : Memory} {rc : Address} {stack : Region}

theorem Generated.of_call {p : Address}
    (result : KeyOutcome i rc (compressedAt t p)) (out : p = (pointArea i).base)
    (keep : Changes (held i) n t (pointArea i).Contains) : Generated i n t rc := by
  subst p
  exact ⟨result,keep⟩

theorem Generated.material (h : Generated i n t rc) (v : i.layout.Valid i.send)
    (valid : i.Valid) (w : waiting i = some j)
    (sub : Within stack i.layout.stack) (start : ∀ p, held i p → m.read8 p = i.mem.read8 p)
    (draw : Sample.key.Effect i (held i) stack m n) :
    Changes (held i) i.mem t (keyWrites i) ∧
    (∀ u, publicKey (ephemeral i) = some u → rc = 0 ∧ Ready i j u t) ∧
    (publicKey (ephemeral i) = none → rc = 4) := by
  obtain ⟨keep,scalar⟩ := key_frame v sub start draw h.2
  refine ⟨keep,?_,?_⟩
  · intro u ok
    obtain ⟨zero,point⟩ := key_output h.1 ok
    exact ⟨zero,prepare_data v valid w keep scalar point⟩
  · intro bad
    have result := h.1
    rw [KeyOutcome,bad] at result
    exact result

end Discv5.OnWhoareyou
