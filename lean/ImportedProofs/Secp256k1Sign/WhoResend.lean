import ImportedProofs.Secp256k1Sign.WhoWire
import ImportedProofs.Discv5RequestsResend.Round

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open PacketEncode (SameBytes)
open RequestDispatch (marker record wireAt marker_same wire_same)
open RequestsResend (Counts eligible compare_stable match_iff queue run send)
open SendMessage (Word)

set_option maxRecDepth 36000
set_option maxHeartbeats 2000000

/-- The answered request is excluded by address. Only its identifier and
endpoint participate in the scan. The other slots still contain their
original message inputs. -/
structure ResendView (i : Input) (j : Fin 32) (m : Memory) : Prop where
  id : ∀ b < 32, RequestsResend.bytes m (request i j.val) b =
    RequestsResend.bytes i.mem (request i j.val) b
  endpoint : ∀ b < 32, RequestsResend.bytes m (request i j.val + 72) b =
    RequestsResend.bytes i.mem (request i j.val + 72) b
  answered : marker m i.layout j.val = 2
  other : ∀ k : Fin 32, k ≠ j → SameBytes i.mem m (record i.layout k.val)
  seq : SameBytes i.mem m (RequestDispatch.sequence i.layout)

variable {i : Input} {j : Fin 32} {m n : Memory}

theorem ResendView.counts (h : ResendView i j m) (c : Counts i.layout i.mem) :
    Counts i.layout m := by
  intro k live
  by_cases eq : k = j
  · subst k
    rw [h.answered] at live
    contradiction
  · have keep := h.other k eq
    rw [marker_same keep] at live
    rw [show m.read8 ((record i.layout k.val).base + 136) =
      i.mem.read8 ((record i.layout k.val).base + 136) from
      keep.octet 136 (by change 136 < 152; decide)]
    exact c k live

theorem ResendView.visit (h : ResendView i j m) (k : Fin 32) :
    eligible m i.layout (request i j.val) k.val =
      eligible i.mem i.layout (request i j.val) k.val := by
  by_cases eq : k = j
  · subst k
    simp [eligible,request]
  have keep := h.other k eq
  have id := compare_stable (a := (record i.layout k.val).base)
    (fun b hb => keep.octet b (by change b < 152; omega)) h.id
  have ep := compare_stable (a := (record i.layout k.val).base + 72) (fun b hb => by
    unfold RequestsResend.bytes
    have oct := keep.octet (72+b) (by change 72+b < 152; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at oct
    exact oct) h.endpoint
  dsimp only [eligible]
  rw [marker_same keep,id,ep]

theorem ResendView.order (h : ResendView i j m) :
    queue m i.layout (request i j.val) = queue i.mem i.layout (request i j.val) := by
  apply List.filter_congr
  intro k hk
  exact h.visit ⟨k,List.mem_range.mp hk⟩

theorem ResendView.emissions (h : ResendView i j m) (c : Counts i.layout i.mem)
    (input : SendMessage.Input) :
    RequestsResend.reference m i.layout input (request i j.val) =
      RequestsResend.reference i.mem i.layout input (request i j.val) := by
  unfold RequestsResend.reference
  rw [h.order]
  generalize eq : queue i.mem i.layout (request i j.val) = js
  have selected : ∀ b ∈ js, b < 32 ∧ eligible i.mem i.layout (request i j.val) b = true := by
    subst js
    intro b hb
    exact ⟨List.mem_range.mp (List.mem_filter.mp hb).1,(List.mem_filter.mp hb).2⟩
  clear eq
  induction js generalizing input with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨bound,hit⟩ := selected b (List.mem_cons_self ..)
    obtain ⟨ne,live,_⟩ := match_iff.mp hit
    let slot : Fin 32 := ⟨b,bound⟩
    have diff : slot ≠ j := by
      intro same
      apply ne
      exact congrArg (fun z : Fin 32 => request i z.val) same
    have wire := wire_same (h.other slot diff) h.seq (c slot live)
    have sent : send m i.layout input b = send i.mem i.layout input b := by
      unfold send
      change wireAt m i.layout b = _ at wire
      rw [wire]
    rw [run,run,sent,ih _ (fun z hz => selected z (List.mem_cons_of_mem _ hz))]

end Discv5.OnWhoareyou
