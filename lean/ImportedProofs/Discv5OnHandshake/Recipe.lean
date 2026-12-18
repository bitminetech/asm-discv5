import ImportedProofs.Discv5OnHandshake.Loan
import ImportedProofs.Discv5OnMessagePacket.Intact

namespace Discv5.OnHandshake
open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (PacketData Intact)
open AES128GHASH.RV64 (octets)
open DeriveKeys (Buffers vectorAt)

inductive Party where
  | initiator
  | recipient
  deriving DecidableEq

def Party.port : Party → Port
  | .initiator => .sender
  | .recipient => .recipient

def Party.src (l : Layout) : Party → Region
  | .initiator => atOffset l.scratch 176 32
  | .recipient => atOffset l.stateArea 72 32

def Party.dst (l : Layout) : Party → Region
  | .initiator => atOffset l.scratch 11024 32
  | .recipient => atOffset l.scratch 11056 32

variable {l : Layout} {d : SendMessage.Input} {j : Nat} {i : Input} {m n : Memory}

def HeldBytes (l : Layout) (r : Region) := r.Valid ∧ ∀ p, r.Contains p → PacketData l p

theorem Party.bounds (v : l.Valid d) (side : Party) :
    HeldBytes l (side.src l) ∧ Within (side.dst l) l.scratch ∧
    (side.src l).Disjoint (side.dst l) := by
  have room := v.room
  have left : Within (atOffset l.scratch 176 32) l.scratch :=
    offset_within v.scratch.1 (by omega) (by decide)
  have right : Within (atOffset l.stateArea 72 32) l.stateArea :=
    offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)
  cases side with
  | initiator =>
    exact ⟨⟨left.1,fun p h => .inl (left.2 p h)⟩,
      offset_within (off := 11024) (n := 32) v.scratch.1 (by omega) (by decide),
      offsets_apart (off := 176) (n := 32) (other := 11024) (size := 32)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide)⟩
  | recipient =>
    have dest : Within (atOffset l.scratch 11056 32) l.scratch :=
      offset_within v.scratch.1 (by omega) (by decide)
    exact ⟨⟨right.1,fun p h => .inr (.inr (right.2 p h))⟩,dest,
      right.left (dest.right v.stateScratch)⟩

theorem party_separation (v : l.Valid d) :
    (Party.initiator.dst l).Disjoint (Party.recipient.dst l) := by
  have room := v.room
  exact offsets_apart (off := 11024) (n := 32) (other := 11056) (size := 32)
    v.scratch.1 (by decide) (by omega) (by decide) (by decide)

def Retain (l : Layout) (r : Region) (m n : Memory) :=
  ∀ p, PacketData l p → ¬r.Contains p → n.read8 p = m.read8 p

structure Moved (l : Layout) (side : Party) (m n : Memory) : Prop where
  content : octets n (side.dst l).base 32 = octets m (side.src l).base 32
  rest : Retain l (side.dst l) m n

theorem kept_octets {r : Region} (valid : r.Valid)
    (reads : ∀ p, r.Contains p → n.read8 p = m.read8 p) :
    octets n r.base r.bytes = octets m r.base r.bytes := by
  unfold octets
  apply List.map_congr_left
  intro k hk
  rw [reads _ (Crypto.ARM64.Imported.caller_region_contains_offset r valid k (List.mem_range.mp hk))]

theorem Retain.read {r part : Region} (h : Retain l r m n) (w : HeldBytes l part)
    (sep : part.Disjoint r) :
    octets n part.base part.bytes = octets m part.base part.bytes :=
  kept_octets w.1 (fun p hp => h _ (w.2 p hp) (fun a => sep p ⟨hp,a⟩))

theorem HeldBytes.scratch {r : Region} (h : Within r l.scratch) : HeldBytes l r :=
  ⟨h.1,fun p hp => .inl (h.2 p hp)⟩

theorem HeldBytes.state {r : Region} (h : Within r l.stateArea) : HeldBytes l r :=
  ⟨h.1,fun p hp => .inr (.inr (h.2 p hp))⟩

structure Ingredients (l : Layout) (i : Input) (j : Nat) (m : Memory) : Prop where
  scalar : octets m l.state 32 = i.privateKey.toList
  peer : octets m (l.scratch.base + 296) 33 = (ephemeral i).toList
  challenge : octets m (keyBuffers l j).challenge 63 = (i.challenge j).toList

structure Recipe (l : Layout) (i : Input) (j : Nat) (m : Memory) : Prop
    extends Ingredients l i j m where
  first : octets m (Party.initiator.dst l).base 32 = i.sender.toList
  second : octets m (Party.recipient.dst l).base 32 = i.recipient.toList

theorem vector_at {p : Word} {k : Nat} {v : Vector UInt8 k}
    (read : octets m p k = v.toList) : vectorAt m p k = v := by
  simp [vectorAt,read,Vector.toList]

theorem Recipe.input (data : Recipe l i j m) : (keyBuffers l j).input m = derivation i j := by
  have right : (keyBuffers l j).ids + 32#64 = (Party.recipient.dst l).base := by
    change l.scratch.base + 11024#64 + 32#64 = _
    rw [BitVec.add_assoc]
    rfl
  unfold Buffers.input derivation
  rw [right]
  change DeriveKeys.Input.mk (vectorAt m l.state 32) (vectorAt m (l.scratch.base + 296) 33)
    (vectorAt m (keyBuffers l j).challenge 63) (vectorAt m (Party.initiator.dst l).base 32)
    (vectorAt m (Party.recipient.dst l).base 32) = _
  rw [vector_at data.scalar,vector_at data.peer,vector_at data.challenge,
    vector_at data.first,vector_at data.second]

end Discv5.OnHandshake
