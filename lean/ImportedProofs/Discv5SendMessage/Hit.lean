import ImportedProofs.Discv5SendMessage.Probe

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)
open Crypto.HMACSHA256 (EncodedByteList)
open Layout (atOffset)

variable {l : Layout} {i : Input} {r m n t u : Memory} {code : Address → Prop} {j : Nat}

def CountBytes (l : Layout) (i : Input) (j : Nat) (t : Memory) :=
  ∀ k < 4, t.read8 (l.nonce.base+BitVec.ofNat 64 k) =
    StoreBE.byteAt ((i.sessions j).counter+1) (4-1-k)

theorem hit_nonce (v : l.Valid i) (count : CountBytes l i j t)
    (tail : DrawEffect l i code t u .suffix (i.start+1)) :
    Bytes u l.nonce.base (session i j).nonce.toList := by
  have kept : SameBytes t u (atOffset l.scratch 1216 4) :=
    (tail.scratch v).keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  apply session_nonce
  · intro k hk
    exact (kept.octet k hk).trans (count k hk)
  · have addr : l.nonce.base+4 = (DrawSite.suffix.region l).base := by
      change l.scratch.base+1216#64+4#64 = _
      rw [BitVec.add_assoc]
      rfl
    rw [addr]
    exact tail.bytes

theorem hit_key (v : l.Valid i) (bound : j < 256)
    (iv : Generated l r m (i.start+1)) (write : Stamped l i j code m n)
    (head : ScratchOnly l n t 1216 4) (tail : DrawEffect l i code t u .suffix (i.start+1)) :
    SameBytes r u (l.writeKey j) := by
  have inSessions := (Layout.slot_fields v bound).2.1.trans (Layout.slot_inside v bound)
  have inState := (Layout.field_state v bound).2.1
  have a := (iv.sessions v).inside (d := l.writeKey j) inSessions
  have b := head.state.inside (d := l.writeKey j) inState
  have c := (tail.generated.sessions v).inside (d := l.writeKey j) inSessions
  exact a.trans (write.key.trans (b.trans c))

theorem hit_message (v : l.Valid i) (write : Stamped l i j code m n)
    (head : ScratchOnly l n t 1216 4) (tail : DrawEffect l i code t u .suffix (i.start+1)) :
    SameBytes m u l.plaintext := by
  have room := v.room
  have a : SameBytes m n l.plaintext := write.scratch.slice (off := 5472) (len := 1304) (by omega)
  have b : SameBytes n t l.plaintext :=
    head.scratch.keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  have c : SameBytes t u l.plaintext :=
    (tail.scratch v).keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  exact a.trans (b.trans c)

theorem prepare_session (v : l.Valid i) (found : selected i = some j)
    (initial : Inputs r l i) (iv : Generated l r m (i.start+1))
    (plain : SameBytes r m l.plaintext) (write : Stamped l i j code m n)
    (head : ScratchOnly l n t 1216 4) (count : CountBytes l i j t)
    (tail : DrawEffect l i code t u .suffix (i.start+1)) :
    ReadyBody u l i ∧ StateChange l r u (reference i).next (reference i).update := by
  have bound := selected_bound found
  have key := hit_key v bound iv write head tail
  have msg := plain.trans (hit_message v write head tail)
  have cursor := Generated.of_same head.state tail.generated
  rw [BitVec.add_assoc] at cursor
  refine ⟨session_body found (hit_nonce v count tail)
      (key.initial_bytes ?_ (initial.key j bound)) (msg.list v.message (Nat.le_refl 1304) initial.message),
    session_commit v found iv write.session cursor⟩
  change (i.sessions j).writeKey.toList.length ≤ 16
  simp

end Discv5.SendMessage
