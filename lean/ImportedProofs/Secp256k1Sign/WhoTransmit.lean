import ImportedProofs.Secp256k1Sign.WhoSealed
import ImportedProofs.Secp256k1Sign.WhoQueue
import ImportedProofs.Secp256k1Sign.WhoAnswered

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

open RequestDispatch (selectSlot record_endpoint)
variable {out : PacketEncode.Output}

theorem SessionState.table (h : SessionState i k m x) (v : i.layout.Valid i.send) :
    SameBytes i.mem m (RequestDispatch.requestTable i.layout) := by
  have full : i.layout.stateArea.bytes = 245392 := rfl
  have r := offset_within (off := 233136) (n := 4864) v.state.1 (by omega) (by decide)
  have slot : Within (chosenSlot i) i.layout.sessionArea :=
    slot_inside v (show selected i < 256 from SessionPut.selected_bound _ _ _)
  refine ⟨r.1,?_⟩
  intro q hit
  apply h.other q (r.2 _ hit)
  · exact fun bad => offsets_apart (off := 144) (n := 8) (other := 233136) (size := 4864)
      v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨bad,hit⟩
  · exact fun bad => offsets_apart (off := 200112) (n := 112*256) (other := 233136) (size := 4864)
      v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨slot.2 _ bad,hit⟩

theorem Sealed.queue (h : Sealed i k out m) (v : i.layout.Valid i.send) (input : i.Valid)
    (w : waiting i = some j.val) (actions : SameBytes i.mem m i.layout.actions) :
    SendMessage.Queue m (selectSlot i.layout j) i.send := by
  have slot := (h.state.message v input w).slot
  have ctx : SameBytes i.mem m (⟨i.layout.scratch.base,232⟩ : Region) := by
    simpa only [atOffset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.state.context
  have room := v.queue
  have size := v.capacity
  refine ⟨(ctx.word 16 (by change 16+8 ≤ 232; decide)).trans input.core.ptr,
    (actions.first (by omega)).trans input.core.capacity,(actions.word 16 (by omega)).trans input.core.used,?_⟩
  intro b
  rw [record_endpoint (j := j) (l := selectSlot i.layout j) rfl]
  change m.read8 (request i j.val + 72 + BitVec.ofNat 64 b.val) = _
  apply Eq.trans _ ((input.peer j.val w).endpoint b)
  rw [BitVec.add_assoc]
  have byte := slot.octet (72+b.val) (by change 72+b.val < 152; omega)
  rw [BitVec.ofNat_add] at byte
  exact byte

theorem Sealed.keep (h : Sealed i k out m) (v : i.layout.Valid i.send)
    (same : ∀ q, held i q → n.read8 q = m.read8 q) : Sealed i k out n := by
  have room := v.room
  have frame : Changes (held i) m n i.layout.plaintext.Contains := fun q seen _ => same q seen
  obtain ⟨state,update⟩ := h.state.scratch (off := 5472) (len := 1304) v (by decide)
    (by omega) (by decide) frame
  have nonceArea := update.outside (other := 1216) (size := 12) (by omega) (by decide) (by decide)
  have wireArea := update.outside (other := 6776) (size := 1304) (by omega) (by decide) (by decide)
  refine ⟨state,nonceArea.initial_bytes (by rw [Vector.length_toList]; exact Nat.le_refl 12)
    h.nonceBytes,h.packet.limit,wireArea.list ?_ (Nat.le_refl 1304) h.packet.output⟩
  have limit := h.packet.limit
  simp [Crypto.Reference.ByteList.WellFormed]
  omega

end Discv5.OnWhoareyou
