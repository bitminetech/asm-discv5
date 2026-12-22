import ImportedProofs.Secp256k1Sign.WhoRebase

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

theorem active_of_visit (l : SendMessage.Layout) (m : Memory) (k j : Fin 32)
    (hit : Op.message a ∈ visit l m k j ∨ Op.send a ∈ visit l m k j) :
    active l m k a.val = true := by
  rw [RequestsResend.selected]
  unfold visit at hit
  split_ifs at hit <;> simp at hit
  subst a
  exact ⟨by assumption,by assumption,by assumption,by assumption⟩

theorem active_of_script {l : SendMessage.Layout}
    (hit : Op.message a ∈ script l m j ∨ Op.send a ∈ script l m j) :
    active l m j a.val = true := by
  simp only [script,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,false_or,
    reduceCtorEq] at hit
  suffices all : ∀ r, Op.message a ∈ visits l m j r ∨ Op.send a ∈ visits l m j r →
      active l m j a.val = true from all 32 hit
  clear hit
  intro r
  induction r with
  | zero => simp [visits]
  | succ r ih =>
    intro hit
    rw [visits] at hit
    split at hit
    · simp only [List.mem_append,List.mem_cons,reduceCtorEq,List.not_mem_nil,or_false] at hit
      rcases hit with (left|right)|(left|right)
      · exact ih (.inl left)
      · exact active_of_visit _ _ _ _ (.inl right)
      · exact ih (.inr left)
      · exact active_of_visit _ _ _ _ (.inr right)
    · simp only [List.append_nil] at hit
      exact ih hit

theorem ResendView.wire (h : ResendView i j m) (c : Counts i.layout i.mem)
    (yes : active i.layout i.mem j a.val = true) :
    wireAt m i.layout a.val = wireAt i.mem i.layout a.val := by
  obtain ⟨ne,live,_⟩ := (RequestsResend.selected a).mp yes
  have diff : a ≠ j := fun eq => ne (congrArg (fun z : Fin 32 => request i z.val) eq)
  exact wire_same (h.other a diff) h.seq (c a live)

theorem ResendView.feed_eq (h : ResendView i j m) (c : Counts i.layout i.mem)
    (start : SendMessage.Input) (r : Nat) (bound : r ≤ 32) :
    feed i.layout m j start r = feed i.layout i.mem j start r := by
  have eq : indices i.layout m j r = indices i.layout i.mem j r := by
    apply List.filter_congr
    intro a ha
    exact h.visit ⟨a,lt_of_lt_of_le (List.mem_range.mp ha) bound⟩
  unfold feed
  rw [eq]
  generalize hs : indices i.layout i.mem j r = js
  have picked : ∀ b ∈ js, b < 32 ∧ active i.layout i.mem j b = true := by
    subst js
    intro b hb
    obtain ⟨hr,yes⟩ := List.mem_filter.mp hb
    exact ⟨lt_of_lt_of_le (List.mem_range.mp hr) bound,yes⟩
  clear hs
  induction js generalizing start with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb,yes⟩ := picked b (List.mem_cons_self ..)
    have wire := h.wire (a := ⟨b,hb⟩) c yes
    have same : send m i.layout start b = send i.mem i.layout start b := by
      unfold send
      change wireAt m i.layout b = _ at wire
      rw [wire]
    rw [evolve,evolve,same,ih _ (fun z hz => picked z (List.mem_cons_of_mem _ hz))]

theorem ResendView.issue_eq (h : ResendView i j m) (c : Counts i.layout i.mem)
    (start : SendMessage.Input) (yes : active i.layout i.mem j a.val = true) :
    issue i.layout m j start a = issue i.layout i.mem j start a := by
  unfold issue
  rw [h.feed_eq c start _ (Nat.le_of_lt a.isLt)]
  unfold send
  rw [h.wire c yes]

end Discv5.OnWhoareyou
