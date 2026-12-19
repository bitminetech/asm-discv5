import ImportedProofs.Discv5OnHandshake.Effects

namespace Discv5.OnHandshake

open Arm64 (Memory)
open SendMessage (Layout Within offsets_apart offset_within)
open PacketEncode (SameBytes)
open OnMessagePacket (Intact marker marker_inside ScanFrame challengeSlot)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n t u : Memory}
  {j : Nat} {keys : SessionKeys}

/-- Abstract the scratch bytes touched during authentication. The action
    buffer and every non-marker state byte still have their entry values. -/
structure Pending (l : Layout) (i : Input) (m n : Memory) : Prop where
  state : ∀ a, l.stateArea.Contains a → (∀ k < 32, ¬(marker l k).Contains a) →
    n.read8 a = m.read8 a
  stamps : ∀ k < 32, n.read64 (marker l k).base = timestamp i k
  actions : SameBytes m n l.actions
  packet : SameBytes m n (packetPrefix l)

theorem pending (v : l.Valid d) (frame : ScanFrame l m n)
    (marks : ∀ k < 32, n.read64 ((challengeSlot l k).base + 64) = timestamp i k) :
    Pending l i m n := by
  refine ⟨?_,marks,frame.actions v,(frame.scratch v).inside (prefix_inside v)⟩
  intro a ha
  exact frame a (.inr (.inr ha)) (fun hit => v.stackState a ⟨hit,ha⟩)

theorem Pending.advance (h : Pending l i m n) (v : l.Valid d) (same : Unchanged l n t) :
    Pending l i m t := by
  refine ⟨fun a ha ne => (same.state.byte a ha).trans (h.state a ha ne),?_,
    h.actions.trans same.queue,h.packet.trans same.packet⟩
  intro k hk
  exact ((same.state.inside (marker_inside v hk)).first (Nat.le_refl _)).trans (h.stamps k hk)

/-- Freeze the precise pre-installation and post-installation memories.
    The installed slot includes the counter, both keys and the endpoint. -/
def Updated (l : Layout) (i : Input) (j : Nat) (keys : SessionKeys) (m n : Memory) :=
  ∃ a b, Pending l i m a ∧ Installed l i keys a b ∧ Consumed l j b n

def Prepared (l : Layout) (i : Input) (j : Nat) (keys : SessionKeys) (m n : Memory) :=
  ∃ t, Updated l i j keys m t ∧ Intact l t n

theorem Updated.prepare (h : Updated l i j keys m n) : Prepared l i j keys m n :=
  ⟨_,h,Intact.refl _ _⟩

theorem Prepared.advance (h : Prepared l i j keys m n) (step : Intact l n t) :
    Prepared l i j keys m t := by
  obtain ⟨_,update,keep⟩ := h
  exact ⟨_,update,keep.trans step⟩

theorem Prepared.stamps (h : Prepared l i j keys m n) (v : l.Valid d) (bound : j < 32)
    (k : Nat) (hk : k < 32) :
    n.read64 (marker l k).base = if k = j then 0 else timestamp i k := by
  obtain ⟨t,⟨a,b,before,install,consume⟩,keep⟩ := h
  have area := marker_inside v hk
  have last := ((keep.state v).inside area).first (Nat.le_refl _)
  rw [last,consume.markers v bound k hk]
  have sep : l.sessionArea.Disjoint (OnMessagePacket.challengeTable l) :=
    offsets_apart (off := 200112) (n := 112*256) (other := 228784) (size := 32*136)
      v.state.1 (by decide) (by change 228784+32*136 ≤ 245392; decide) (by decide) (by decide)
  have unchanged : SameBytes a b (marker l k) :=
    ⟨area.1,fun x hx => install.unchanged x (.inr (.inr (area.2 _ hx)))
      (fun y => sep x ⟨(SendMessage.Layout.slot_inside v (selected_bound i)).2 _ y,
        (marker_in_table v hk).2 _ hx⟩)⟩
  rw [unchanged.first (Nat.le_refl _),before.stamps k hk]

theorem Prepared.queue (h : Prepared l i j keys m n) (v : l.Valid d) (bound : j < 32) :
    SameBytes m n l.actions := by
  obtain ⟨_,⟨_,_,before,install,consume⟩,keep⟩ := h
  exact before.actions.trans (((install.replyData v).queue).trans
    (((consume.frame bound).actions v).trans (keep.actions v)))

/-- Node-add reads its complete routing input before the session array.
    Challenge expiry, key installation and consumption preserve this prefix. -/
def routingInput (l : Layout) := Layout.atOffset l.stateArea 0 200112

theorem Prepared.routing (h : Prepared l i j keys m n) (v : l.Valid d) (bound : j < 32) :
    SameBytes m n (routingInput l) ∧ SameBytes m n (packetPrefix l) := by
  obtain ⟨_,⟨_,_,before,install,consume⟩,keep⟩ := h
  have sep : (routingInput l).Disjoint l.sessionArea :=
    offsets_apart (off := 0) (n := 200112) (other := 200112) (size := 112*256)
      v.state.1 (by decide) (by change 200112+112*256 ≤ 245392; decide) (by decide) (by decide)
  have inside : Within (routingInput l) l.stateArea :=
    offset_within (off := 0) (n := 200112) v.state.1 (by change 0+200112 ≤ 245392; decide) (by decide)
  have away : (routingInput l).Disjoint (OnMessagePacket.challengeTable l) :=
    offsets_apart (off := 0) (n := 200112) (other := 228784) (size := 32*136)
      v.state.1 (by decide) (by change 228784+32*136 ≤ 245392; decide) (by decide) (by decide)
  have frame := consume.frame bound
  refine ⟨⟨inside.1,?_⟩,before.packet.trans
    (((install.workspace v).trans ((frame.scratch v).trans (keep.scratch v))).inside (prefix_inside v))⟩
  intro a ha
  have st := inside.2 a ha
  have data : OnMessagePacket.PacketData l a := .inr (.inr st)
  have outside : ∀ k < 32, ¬(marker l k).Contains a :=
    fun _ hk hit => away a ⟨ha,(marker_in_table v hk).2 _ hit⟩
  exact (keep a data).trans ((frame a data (OnMessagePacket.packet_stack v data) outside).trans
    ((install.unchanged a data (fun y => sep a ⟨ha,(Layout.slot_inside v (selected_bound i)).2 _ y⟩)).trans
      (before.state a st outside)))

end Discv5.OnHandshake
