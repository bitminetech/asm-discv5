import ImportedProofs.Secp256k1Sign.WhoCompleted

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

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference PacketEncode.reference

theorem Consumed.unchanged (h : Consumed i m) (v : i.layout.Valid i.send) (a : Fin 32) :
    SameBytes i.mem m (record i.layout a.val) := by
  have sub := RequestDispatch.inside_table v a.isLt
  have dis := offsets_apart (off := 144) (n := 8) (other := 233136) (size := 4864) v.state.1
    (by decide) (by change 233136+4864 ≤ 245392; decide) (by decide) (by decide)
  exact ⟨sub.1,fun q hit => h.kept.state q ((record_inside v a.isLt).2 q hit)
    (fun bad => dis q ⟨bad,sub.2 q hit⟩)⟩

theorem Consumed.waiting_request (h : Consumed i m) (v : i.layout.Valid i.send)
    (w : waiting i = some j.val) :
    marker m i.layout j.val = 1 ∧
    m.read64 (request i j.val + 128) = i.mem.read64 (request i j.val + 128) := by
  have same := h.unchanged v j
  exact ⟨(marker_same same).trans (waiting_iff.mp w).2,
    same.word 128 (by change 128+8 ≤ 152; decide)⟩

theorem deliveries_rebase (i : Input) (j : Fin 32) (k : SessionKeys) (out : PacketEncode.Output) :
    deliveries (forResend i) j k out = deliveries i j k out := by
  have eq (start : SendMessage.Input) (order : List Nat) :
      RequestsResend.run i.mem (forResend i).layout start order =
        RequestsResend.run i.mem i.layout start order := by
    induction order generalizing start with
    | nil => rfl
    | cons a rest ih =>
      rw [RequestsResend.run,RequestsResend.run,ih]
      rfl
  exact eq (forwarded i k out) (RequestsResend.queue i.mem i.layout (request i j.val))

/-- The effect list is observed at the public state and action buffers.
The successful path includes the intermediate packet and session state
before the scan updates the other outstanding requests. -/
inductive Realizes (i : Input) (code : Address → Prop) (n : Memory) : List Effect → Prop
  | idle (state : SameBytes i.mem n i.layout.stateArea)
      (queue : SameBytes i.mem n i.layout.actions) : Realizes i code n []
  | stopped (j : Fin 32) (count : n.read64 i.layout.cursor.base = i.send.start + 1)
      (rest : ∀ p, i.layout.stateArea.Contains p → ¬i.layout.cursor.Contains p → n.read8 p = i.mem.read8 p)
      (table : ∀ a : Fin 32, SameBytes i.mem n (record i.layout a.val))
      (pending : marker n i.layout j.val = 1)
      (deadline : n.read64 (request i j.val + 128) = i.mem.read64 (request i j.val + 128))
      (queue : SameBytes i.mem n i.layout.actions) :
      Realizes i code n [.advance (afterKey i)]
  | sent (j : Fin 32) (keys : SessionKeys) (out : PacketEncode.Output) (buf pre : Memory)
      (sealed : Sealed i keys out buf)
      (post : Posted i j keys out buf pre)
      (scan : CompletedScan (forResend i) j keys out code pre n)
      (resends : RequestsResend.History (forResend i).layout code pre (deliveries i j keys out) n) :
      Realizes i code n
        ([.advance (afterKey i),.install (selected i) (installation i keys),
          .advance (afterIV i),.advance (afterNonce i)] ++
          (enqueue i.send out.wire).toList.map Effect.send ++
          [.answered j.val (nonce i) (i.send.now + 1000),.resend (deliveries i j keys out)])

def Correct (i : Input) (code : Address → Prop) (n : Memory) := Realizes i code n (reference i)

theorem correct_idle (w : waiting i = none) (state : SameBytes i.mem n i.layout.stateArea)
    (queue : SameBytes i.mem n i.layout.actions) : Correct i code n := by
  rw [Correct,ignored w]
  exact .idle state queue

theorem Consumed.correct (h : Consumed i n) (v : i.layout.Valid i.send)
    (w : waiting i = some j.val) (queue : SameBytes i.mem n i.layout.actions)
    (ref : reference i = [.advance (afterKey i)]) : Correct i code n := by
  obtain ⟨pending,deadline⟩ := h.waiting_request v w
  rw [Correct,ref]
  exact .stopped j h.rejected.1 h.rejected.2 (h.unchanged v) pending deadline queue

theorem CompletedScan.correct (scan : CompletedScan (forResend i) j k out code m n)
    (w : waiting i = some j.val) (key : publicKey (ephemeral i) = some pt)
    (derived : DeriveKeys.reference (derivation i j.val) = some k)
    (sign : IDSign.reference (signing i pt) = .ok sig)
    (enc : PacketEncode.reference (packet i j.val pt k sig) = .ok out)
    (sealed : Sealed i k out t) (post : Posted i j k out t m) : Correct i code n := by
  rw [Correct,(successful w key derived sign enc).2]
  refine .sent j k out t m sealed post scan ?_
  rw [← deliveries_rebase i]
  exact scan.delivery.rest

end Discv5.OnWhoareyou
