import ImportedProofs.Secp256k1Sign.WhoEffects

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

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

inductive Rejected (i : Input) (j : Fin 32) : Route → Prop
  | scalar (bad : publicKey (ephemeral i) = none) : Rejected i j .badKey
  | derivationFailed {pt} (key : publicKey (ephemeral i) = some pt)
      (bad : DeriveKeys.reference (derivation i j.val) = none) : Rejected i j .badDerivation
  | signatureFailed {pt keys err} (key : publicKey (ephemeral i) = some pt)
      (derived : DeriveKeys.reference (derivation i j.val) = some keys)
      (bad : IDSign.reference (signing i pt) = .error err) : Rejected i j .badSignature

theorem Rejected.effects {r} (h : Rejected i j r) (w : waiting i = some j.val) :
    route i = r ∧ reference i = [.advance (afterKey i)] := by
  cases h with
  | scalar bad => exact route_key w bad
  | derivationFailed key bad =>
    exact ⟨route_derivation w key bad,by rw [failed_derivation w key bad,(counters i).1]⟩
  | signatureFailed key derived bad =>
    exact ⟨route_signature w key derived bad,by rw [failed_signature w key derived bad,(counters i).1]⟩

end Discv5.OnWhoareyou
