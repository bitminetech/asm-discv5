import ImportedProofs.Discv5OnMessagePacket.ChallengeAreas
import ImportedProofs.Discv5PacketEncode.Agreement

namespace Discv5.OnMessagePacket
open Crypto.Baseline (Region Address)
open SendMessage (Layout Within offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

variable {l : Layout} {d : SendMessage.Input} {m n : Memory} {i : Input} {j : Nat}

def PacketData (l : Layout) (q : Address) : Prop :=
  l.scratch.Contains q ∨ l.actions.Contains q ∨ l.stateArea.Contains q

def ScanFrame (l : Layout) (m n : Memory) : Prop :=
  ∀ q, PacketData l q → ¬l.stack.Contains q → (∀ k < 32, ¬(marker l k).Contains q) →
    n.read8 q = m.read8 q

theorem ScanFrame.trans {t : Memory} (first : ScanFrame l m n) (second : ScanFrame l n t) :
    ScanFrame l m t :=
  fun q p h k => (second q p h k).trans (first q p h k)

theorem ScanFrame.scratch (keep : ScanFrame l m n) (v : l.Valid d) :
    SameBytes m n l.scratch :=
  ⟨v.scratch.1,fun q h => keep q (.inl h) (fun hit => v.stackScratch q ⟨hit,h⟩)
    (fun _ hk hit => v.stateScratch q ⟨(marker_inside v hk).2 q hit,h⟩)⟩

theorem ScanFrame.actions (keep : ScanFrame l m n) (v : l.Valid d) :
    SameBytes m n l.actions :=
  ⟨v.actions.1,fun q h => keep q (.inr (.inl h)) (fun hit => v.stackActions q ⟨hit,h⟩)
    (fun _ hk hit => v.stateActions q ⟨(marker_inside v hk).2 q hit,h⟩)⟩

theorem slots_disjoint (v : l.Valid d) {k : Nat} (hj : j < 32) (hk : k < 32)
    (ne : j ≠ k) : (challengeSlot l j).Disjoint (challengeSlot l k) := by
  have ok := (challenge_table v).2.1
  have length : (challengeTable l).bytes = 32 * 136 := rfl
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact offsets_apart (off := j*136) (n := 136) (other := k*136) (size := 136)
      ok (by omega) (by omega) (by decide) (by decide)
  · exact disjoint_flip (offsets_apart (off := k*136) (n := 136) (other := j*136) (size := 136)
      ok (by omega) (by omega) (by decide) (by decide))

theorem ScanFrame.slot (keep : ScanFrame l m n) (v : l.Valid d) (hj : j < 32)
    {off len : Nat} (room : off + len ≤ 136) (pos : 0 < len) (apart : off+len ≤ 64 ∨ 72 ≤ off) :
    SameBytes m n (atOffset (challengeSlot l j) off len) := by
  have slot := (challenge_slot v hj).1
  have sub := offset_within slot.1 room pos
  refine ⟨sub.1,fun q hit => keep q (.inr (.inr (slot.2 q (sub.2 q hit)))) (fun st => v.stackState q
    ⟨st,slot.2 q (sub.2 q hit)⟩) ?_⟩
  intro k hk mark
  by_cases eq : j = k
  · subst k
    rcases apart with before|after
    · exact offsets_apart (other := 64) (size := 8) slot.1 before
        (by change 64+8 ≤ 136; decide) pos (by decide) q ⟨hit,mark⟩
    · exact offsets_apart (off := 64) (n := 8) slot.1 after room
        (by decide) pos q ⟨mark,hit⟩
  · have subK : Within (marker l k) (challengeSlot l k) :=
      offset_within (challenge_slot v hk).1.1 (by change 64+8 ≤ 136; decide) (by decide)
    exact slots_disjoint v hj hk eq q ⟨sub.2 q hit,subK.2 q mark⟩

theorem ChallengeView.advance (v : l.Valid d) {pass : Pass}
    (start : ChallengeView l i (pass.slots i) m) (keep : ScanFrame l m n)
    (sent : ∀ k < 32, n.read64 ((challengeSlot l k).base + 64) = pass.sent i k)
    (next : ∀ k, pass.sent i k = (afterProbe i k).sent) :
    ChallengeView l i (afterProbe i) n := by
  have scratch := keep.scratch v
  have room := v.room
  refine ⟨(scratch.word 8 (by omega)).trans start.state,
    (scratch.word 24 (by omega)).trans start.clock,?_,?_,?_⟩
  · intro k hk
    exact ((scratch.slice (off := 176) (len := 32) (by omega)).octet k hk).trans
      (start.sender k hk)
  · intro k hk
    exact ((scratch.slice (off := 32) (len := 32) (by omega)).octet k hk).trans
      (start.endpoint k hk)
  · intro k hk
    have peer := keep.slot v hk (off := 0) (len := 64) (by decide) (by decide) (.inl (by decide))
    have prev := start.table k hk
    have fields : (pass.slots i k).identifier = (afterProbe i k).identifier ∧
        (pass.slots i k).endpoint = (afterProbe i k).endpoint := by
      cases pass with
      | allocate => exact ⟨rfl,rfl⟩
      | probe => simp only [Pass.slots,afterProbe]; split <;> exact ⟨rfl,rfl⟩
    refine ⟨(sent k hk).trans (next k),?_,?_⟩
    · rw [← fields.1]
      intro u hu
      have eq := peer.octet u (by change u < 64; omega)
      simp only [atOffset,BitVec.add_zero] at eq
      exact eq.trans (prev.sender u hu)
    · rw [← fields.2]
      intro u hu
      have eq := (peer.slice (off := 32) (len := 32) (by change 32+32 ≤ 64; decide)).octet u hu
      simp only [atOffset,BitVec.add_zero] at eq
      exact eq.trans (prev.endpoint u hu)

end Discv5.OnMessagePacket
