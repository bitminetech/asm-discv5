import ImportedProofs.Secp256k1Sign.WhoScanPublic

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

open RequestsResend (ResultAt Written)

structure CompletedScan (i : Input) (j : Fin 32) (k : SessionKeys) (out : PacketEncode.Output)
    (code : Address → Prop) (m n : Memory) : Prop where
  delivery : Delivered i j k out code m n
  slots : ∀ a : Fin 32, a ≠ j → ResultAt i.layout j i.mem n (forwarded i k out) a
  finalState : Core n i.layout (feed i.layout i.mem j (forwarded i k out) 32)
  epoch : SameBytes i.mem n (RequestDispatch.sequence i.layout)
  counter : SameBytes m n (RequestDispatch.requestCounter i.layout)
  text : ∀ q, code q → n.read8 q = m.read8 q

theorem ResendView.result_at (h : ResendView i j m) (c : Counts i.layout i.mem)
    {start : SendMessage.Input} (round : Round i.layout code j m n start 32)
    (ne : a ≠ j) : ResultAt i.layout j i.mem n start a := by
  have prev := h.other a ne
  have final := round.earlier a a.isLt
  have eq : active i.layout m j a.val = active i.layout i.mem j a.val := h.visit a
  unfold ResultAt at final ⊢
  rw [eq] at final
  cases yes : active i.layout i.mem j a.val <;> rw [yes] at final
  · exact prev.trans final
  · simp only [if_true] at final ⊢
    rw [h.issue_eq c start yes] at final
    exact ⟨final.nonce,final.expiry,fun b hb gap => (final.fixed b hb gap).trans
      (prev.octet b hb)⟩

theorem Posted.completed (h : Posted i j k out t m) (valid : i.layout.Valid i.send)
    (c : Counts i.layout i.mem) (round : Round i.layout code j m n (forwarded i k out) 32) :
    CompletedScan i j k out code m n := by
  refine ⟨h.deliver valid c round,fun _ => h.answer.result_at c round,?_,
    h.answer.seq.trans round.scan.epoch,round.scan.counter,round.scan.text⟩
  rw [← h.answer.feed_eq c _ 32 (by decide)]
  exact round.scan.data

end Discv5.OnWhoareyou
