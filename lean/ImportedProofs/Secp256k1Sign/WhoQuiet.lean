import ImportedProofs.Secp256k1Sign.WhoRetain

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset seed_regions cursor_inside slot_inside session_inside cursor_sessions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2000000
set_option maxRecDepth 34000

variable {i : Input} {j : Fin 32} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

open RequestDispatch (Core Node Protected record record_inside marker_same Space Patch)
open RequestsResend (Counts Round)
variable {out : PacketEncode.Output} {code : Address → Prop} {r : Memory}


open RequestsResend (active Op visit visits script issue feed evolve indices pair send)
open RequestDispatch (marker wireAt wire_same)
variable {a b : Fin 32}

theorem Copied.actions {physical : Address → Address} {dst : Region} {src : Address}
    (h : Copied physical m.read8 n.read8 dst.base src dst.bytes)
    (valid : i.layout.Valid i.send) (room : Within dst i.layout.scratch)
    (unique : ∀ a, i.layout.actions.Contains a → ∀ b, dst.Contains b →
      physical a = physical b → a = b) : SameBytes m n i.layout.actions := by
  refine ⟨valid.actions.1,?_⟩
  intro q seen
  apply h.frame
  intro b hb same
  have hit := caller_region_contains_offset _ room.1 b hb
  exact valid.scratchActions q ⟨(unique _ seen _ hit same).symm ▸ room.2 _ hit,seen⟩

theorem derive_actions {index : Nat} {stack : Region} {rc} (v : i.layout.Valid i.send)
    (sub : Within stack i.layout.stack) (a : Loan i index)
    (h : DeriveKeys.Outcome (keyBuffers i index) stack m n rc) : SameBytes m n i.layout.actions := by
  refine ⟨v.actions.1,?_⟩
  intro q seen
  apply Crypto.ARM64.Imported.read8_of_cell
  exact h.outside q (outside_actions v sub seen) (fun _ hit =>
    v.scratchActions q ⟨a.keys.2 _ hit,seen⟩)

theorem signature_outside (v : i.layout.Valid i.send) {q : Address} (seen : i.layout.actions.Contains q) :
    ¬(signatureArea i).Contains q := by
  have room := v.room
  have sub := offset_within (off := 1296) (n := 64) v.scratch.1 (by omega) (by decide)
  exact fun hit => v.scratchActions q ⟨sub.2 q hit,seen⟩

end Discv5.OnWhoareyou
