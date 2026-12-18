import ImportedProofs.Discv5OnHandshake.Recipe

namespace Discv5.OnHandshake
open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offsets_apart disjoint_flip)
open OnMessagePacket (Intact)
open AES128GHASH.RV64 (octets)

variable {l : Layout} {d : SendMessage.Input} {j : Nat} {i : Input}
  {m n u t a b : Memory} {side : Party}

theorem Intact_read {part : Region} (h : Intact l m n) (w : HeldBytes l part) :
    octets n part.base part.bytes = octets m part.base part.bytes :=
  kept_octets w.1 (fun p hp => h _ (w.2 p hp))

theorem Moved.across (h : Moved l side n u) (v : l.Valid d)
    (before : Intact l m n) (after : Intact l u t) : Moved l side m t := by
  obtain ⟨src,dst,_⟩ := side.bounds v
  have first : (side.src l).bytes = 32 := by cases side <;> rfl
  have last : (side.dst l).bytes = 32 := by cases side <;> rfl
  have fromSrc := Intact_read before src
  have toDst := Intact_read after (HeldBytes.scratch dst)
  rw [first] at fromSrc
  rw [last] at toDst
  exact ⟨toDst.trans (h.content.trans fromSrc),
    fun p hp away => (after p hp).trans ((h.rest p hp away).trans (before p hp))⟩

theorem Ingredients.move (v : l.Valid d) (bound : j < 32)
    (data : Ingredients l i j m) (copy : Moved l side m n) : Ingredients l i j n := by
  have buf := key_loan v bound
  have room := v.room
  have dest := (side.bounds v).2.1
  have outside {r : Region} (sub : Within r l.stateArea) :
      octets n r.base r.bytes = octets m r.base r.bytes :=
    copy.rest.read (HeldBytes.state sub) (sub.left (dest.right v.stateScratch))
  have apart : (keyBuffers l j).publicKey.Disjoint (side.dst l) := by
    cases side
    · exact offsets_apart (off := 296) (n := 33) (other := 11024) (size := 32)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide)
    · exact offsets_apart (off := 296) (n := 33) (other := 11056) (size := 32)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide)
  exact ⟨(outside buf.privateKey).trans data.scalar,
    (copy.rest.read (HeldBytes.scratch buf.publicKey) apart).trans data.peer,
    (outside buf.salt).trans data.challenge⟩

theorem concatenate (v : l.Valid d) (bound : j < 32)
    (data : Ingredients l i j m)
    (sender : octets m (l.scratch.base+176) 32 = i.sender.toList)
    (recipient : octets m (l.state+72) 32 = i.recipient.toList)
    (one : Moved l .initiator m n) (two : Moved l .recipient n t) :
    Recipe l i j t := by
  have first := (Party.initiator.bounds v).2.1
  have other := (Party.recipient.bounds v).1
  have sep : (Party.recipient.src l).Disjoint (Party.initiator.dst l) := by
    exact (show Within (Party.recipient.src l) l.stateArea from
      SendMessage.offset_within (off := 72) (n := 32) v.state.1
        (by change 72+32 ≤ 245392; decide) (by decide)).left (first.right v.stateScratch)
  exact ⟨(data.move v bound one).move v bound two,
    (two.rest.read (HeldBytes.scratch first) (party_separation v)).trans (one.content.trans sender),
    two.content.trans ((one.rest.read other sep).trans recipient)⟩

theorem input_after_copies (v : l.Valid d) (bound : j < 32)
    (data : Ingredients l i j m)
    (sender : octets m (l.scratch.base+176) 32 = i.sender.toList)
    (recipient : octets m (l.state+72) 32 = i.recipient.toList)
    (setup : Intact l m n) (left : Moved l .initiator n u)
    (between : Intact l u t) (right : Moved l .recipient t a) (finish : Intact l a b) :
    (keyBuffers l j).input b = derivation i j :=
  (concatenate v bound data sender recipient (left.across v setup between)
    (right.across v (Intact.refl _ _) finish)).input

end Discv5.OnHandshake
