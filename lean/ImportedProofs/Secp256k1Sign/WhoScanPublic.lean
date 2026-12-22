import ImportedProofs.Secp256k1Sign.WhoScan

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

theorem ResendView.nodes (h : ResendView i j m) (a : Fin 32) :
    pair m i.layout a j 0 = pair i.mem i.layout a j 0 := by
  rw [RequestsResend.identity,RequestsResend.identity]
  by_cases e : a = j
  · subst a
    exact RequestsResend.compare_stable h.id h.id
  exact RequestsResend.compare_stable
    (fun b hb => (h.other a e).octet b (by change b < 152; omega)) h.id

theorem ResendView.endpoints (h : ResendView i j m) (a : Fin 32) :
    pair m i.layout a j 72 = pair i.mem i.layout a j 72 := by
  rw [RequestsResend.endpoint,RequestsResend.endpoint]
  by_cases e : a = j
  · subst a
    exact RequestsResend.compare_stable h.endpoint h.endpoint
  refine RequestsResend.compare_stable ?_ h.endpoint
  intro b hb
  unfold RequestsResend.bytes
  have keep := (h.other a e).octet (72+b) (by change 72+b < 152; omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at keep
  exact keep

def encoding (m : Memory) (l : SendMessage.Layout) (a : Fin 32) :=
  let slot := wireAt m l a.val
  (slot.kind,slot.sequence,slot.distances)

structure ResendPublic (i r : Input) (j : Fin 32) (x y : SendMessage.Input) : Prop where
  layout : i.layout = r.layout
  markers : ∀ a : Fin 32, a ≠ j → marker i.mem i.layout a.val = marker r.mem r.layout a.val
  nodes : ∀ a, pair i.mem i.layout a j 0 = pair r.mem r.layout a j 0
  endpoints : ∀ a, pair i.mem i.layout a j 72 = pair r.mem r.layout a j 72
  messages : ∀ a : Fin 32, active i.layout i.mem j a.val = true →
    encoding i.mem i.layout a = encoding r.mem r.layout a
  sends : ∀ a : Fin 32, active i.layout i.mem j a.val = true →
    SendMessage.PublicChoice (issue i.layout i.mem j x a).input (issue r.layout r.mem j y a).input

variable {r : Input} {one two : SendMessage.Input}

theorem ResendPublic.active_eq (pub : ResendPublic i r j one two) (a : Fin 32) :
    active i.layout i.mem j a.val = true ↔ active r.layout r.mem j a.val = true := by
  rw [RequestsResend.selected,RequestsResend.selected]
  by_cases eq : a = j
  · subst a
    simp
  rw [pub.markers a eq,pub.nodes,pub.endpoints,pub.layout]

theorem ResendPublic.flags (pub : ResendPublic i r j one two)
    (u : ResendView i j m) (v : ResendView r j n) (a : Fin 32) :
    marker m i.layout a.val = marker n i.layout a.val := by
  have keep : marker m i.layout a.val = marker n r.layout a.val := by
    by_cases eq : a = j
    · subst a
      exact u.answered.trans v.answered.symm
    exact (marker_same (u.other a eq)).trans
      ((pub.markers a eq).trans (marker_same (v.other a eq)).symm)
  rwa [← pub.layout] at keep

theorem ResendPublic.message (pub : ResendPublic i r j one two)
    (u : ResendView i j m) (v : ResendView r j n)
    (c : Counts i.layout i.mem) (d : Counts r.layout r.mem)
    (hit : Op.message a ∈ script i.layout m j) :
    (wireAt m i.layout a.val).kind = (wireAt n i.layout a.val).kind ∧
    (wireAt m i.layout a.val).sequence = (wireAt n i.layout a.val).sequence ∧
    (wireAt m i.layout a.val).distances = (wireAt n i.layout a.val).distances := by
  have yes : active i.layout i.mem j a.val = true :=
    (u.visit a).symm.trans (active_of_script (.inl hit))
  have other := v.wire d ((pub.active_eq a).mp yes)
  have eq := pub.messages a yes
  unfold encoding at eq
  rw [← pub.layout] at other eq
  rw [u.wire c yes,other]
  simpa only [Prod.mk.injEq] using eq

theorem ResendPublic.send_choice (pub : ResendPublic i r j one two)
    (u : ResendView i j m) (v : ResendView r j n)
    (c : Counts i.layout i.mem) (d : Counts r.layout r.mem)
    (hit : Op.send a ∈ script i.layout m j) :
    SendMessage.PublicChoice (issue i.layout m j one a).input (issue i.layout n j two a).input := by
  have yes : active i.layout i.mem j a.val = true :=
    (u.visit a).symm.trans (active_of_script (.inr hit))
  have other := v.issue_eq d two ((pub.active_eq a).mp yes)
  have eq := pub.sends a yes
  rw [← pub.layout] at other eq
  rw [u.issue_eq c one yes,other]
  exact eq

end Discv5.OnWhoareyou
