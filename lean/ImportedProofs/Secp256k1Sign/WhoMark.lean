import ImportedProofs.Secp256k1Sign.WhoTransmit
import ImportedProofs.Secp256k1Sign.WhoDelivery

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

open RequestDispatch (Space Patch Edit Protected challenge_within inside_table)
open Copy.ARM64 (readBytes_length)

variable {code : Address → Prop} {out : PacketEncode.Output} {physical : Address → Address}
    {r : Memory}

theorem Copied.nonce (g : Space i.layout i.send code)
    (h : Copied physical m.read8 n.read8 (request i j.val + 112) i.layout.nonce.base 12)
    (unique : ∀ a, Reply.footprint i.layout code a → ∀ b, i.layout.stateArea.Contains b →
      physical a = physical b → a = b) :
    RequestDispatch.Copied i.layout code (request i j.val + 112) i.layout.nonce.base 12 m n := by
  have transfer := RequestDispatch.nonce_transfer g j
  constructor
  · apply List.ext_getElem
    · rw [readBytes_length,readBytes_length]
    intro b hb hb'
    rw [readBytes_length] at hb
    rw [Reply.read_index _ _ _ _ hb,Reply.read_index _ _ _ _ hb]
    exact h.bytes b hb
  · intro q seen away
    apply h.frame
    intro b hb eq
    have hit := caller_region_contains_offset _ transfer.output.1 b hb
    exact away ((unique q seen _ (transfer.output.2 _ hit) eq).symm ▸ hit)

theorem Sealed.answer (h : Sealed i k out m) (g : Space i.layout i.send code)
    (input : i.Valid) (w : waiting i = some j.val)
    (copy : RequestDispatch.Copied i.layout code (request i j.val + 112) i.layout.nonce.base 12 m n)
    (mark : Patch i.layout code n r j 124 1 2)
    (deadline : Patch i.layout code r t j 128 8 (r.read64 (i.layout.scratch.base + 24) + 1000)) :
    Answered i j t ∧ Protected i.layout m t := by
  have v := g.valid
  have edit : Edit i.layout code (RequestDispatch.challenge i.layout j) m n :=
    fun q seen _ free => copy.stable q seen free
  have partialEdit := (edit.enlarge (challenge_within v j)).trans
    (mark.change g (by decide) (by decide))
  have stable := partialEdit.protected g (inside_table v j.isLt)
  have work := SendMessage.work_field (k := 24) (len := 8) stable.work (by decide)
  have context : SameBytes i.mem m (⟨i.layout.scratch.base,232⟩ : Region) := by
    simpa only [atOffset,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.state.context
  have now : r.read64 (i.layout.scratch.base + 24) = i.send.now :=
    (work.first (Nat.le_refl 8)).trans ((context.word 24 (by change 24+8 ≤ 232; decide)).trans
      input.core.now)
  exact OnWhoareyou.answer g (h.state.table v) (h.state.message v input w).seq
    h.nonceBytes copy mark now deadline

end Discv5.OnWhoareyou
