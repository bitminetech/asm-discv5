import ImportedProofs.Discv5OnMessagePacket.Ingress
import ImportedProofs.Discv5OnMessagePacket.MintKeep
import ImportedProofs.Discv5OnMessagePacket.SendKeep
import ImportedProofs.Discv5OnMessagePacket.Posted

namespace Discv5.OnMessagePacket

open Arm64 (Memory)
open SendMessage (Layout Within offset_within offsets_apart)
open PacketEncode (SameBytes)
open SendWhoareyou (Challenge)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {j : Nat} {issue : Bool} {c : Challenge}

/-- Both searches leave the same timestamp image. The second search
    runs only when the first one found no reusable challenge. -/
structure Survey (l : Layout) (i : Input) (m n : Memory) : Prop where
  frame : ScanFrame l m n
  table : ChallengeView l i (afterProbe i) n
  source : MintSource l i n
  queue : QueueData l i n

theorem survey (v : l.Valid d) (start : Ingress l i d m)
    (queue : QueueData l i m) (keep : ScanFrame l m n)
    (sent : ∀ k < 32, n.read64 ((challengeSlot l k).base + 64) = Pass.probe.sent i k) :
    Survey l i m n :=
  ⟨keep,ChallengeView.advance v (pass := .probe) start.scan keep sent (first_sent i),
    start.source.preserved v keep,queue.scanned v keep⟩

theorem Survey.next (x : Survey l i m n) (v : l.Valid d) (miss : (probe i).selected = none)
    (keep : ScanFrame l n t)
    (sent : ∀ k < 32, t.read64 ((challengeSlot l k).base + 64) = Pass.allocate.sent i k) :
    Survey l i m t :=
  ⟨x.frame.trans keep,ChallengeView.advance v (pass := .allocate) x.table keep sent (second_sent miss),
    x.source.preserved v keep,x.queue.scanned v keep⟩

theorem Survey.advance (x : Survey l i m n) (v : l.Valid d) (same : Intact l n t) :
    Survey l i m t :=
  ⟨x.frame.trans same.scan,x.table.stable v (same.stable v),x.source.stable (same.stable v),
    x.queue.scanned v same.scan⟩

def stampValue (i : Input) (j : Nat) (issue : Bool) (k : Nat) : Word :=
  if issue ∧ k = j then i.now + 1 else (afterProbe i k).sent

/-- The selected record, all timestamps and the random cursor are read
    back from the returned native state. All other state is framed. -/
structure ChallengeState (l : Layout) (i : Input) (j : Nat) (issue : Bool) (c : Challenge)
    (m n : Memory) : Prop where
  bound : j < 32
  record : Recorded n.read8 (challengeSlot l j).base c
  sent : ∀ k < 32, n.read64 ((challengeSlot l k).base + 64) = stampValue i j issue k
  counter : n.read64 (l.state + 144) = if issue then i.counter+2 else i.counter
  other : ∀ q, l.stateArea.Contains q → (∀ k < 32, ¬(marker l k).Contains q) →
    (issue = true → ¬(challengeSlot l j).Contains q ∧ ¬l.cursor.Contains q) →
    n.read8 q = m.read8 q

theorem ChallengeState.advance (x : ChallengeState l i j issue c m n) (v : l.Valid d)
    (keep : SameBytes n t l.stateArea) : ChallengeState l i j issue c m t := by
  refine ⟨x.bound,x.record.transfer (keep.inside (challenge_slot v x.bound).1),?_,?_,
    fun q h a b => (keep.byte q h).trans (x.other q h a b)⟩
  · intro k hk
    exact ((keep.inside (challenge_slot v hk).1).word 64 (by change 64+8 ≤ 136; decide)).trans
      (x.sent k hk)
  · exact (keep.word 144 (by change 144+8 ≤ 245392; decide)).trans x.counter

theorem ChallengeState.initial (x : ChallengeState l i j issue c n t)
    (keep : SameBytes m n l.stateArea) : ChallengeState l i j issue c m t :=
  ⟨x.bound,x.record,x.sent,x.counter,fun q h a b => (x.other q h a b).trans (keep.byte q h)⟩

theorem Survey.reuse (x : Survey l i m n) (v : l.Valid d) (pending : Pending l i m)
    (hit : (probe i).selected = some j) : ChallengeState l i j false (i.pending j) m n := by
  refine ⟨(reuse_path hit).2.1,reuse_record v pending hit x.frame,?_,x.source.counter,?_⟩
  · intro k hk
    simpa only [stampValue,Bool.false_eq_true,false_and,if_false] using (x.table.table k hk).sent
  · intro q h a _
    exact x.frame q (.inr (.inr h)) (fun st => v.stackState q ⟨st,h⟩) a

theorem Survey.issued (x : Survey l i m n) (v : l.Valid d) (hj : j < 32)
    (written : Recorded t.read8 (challengeSlot l j).base (fresh i))
    (stamp : t.read64 ((challengeSlot l j).base + 64) = i.now + 1)
    (counter : t.read64 (l.state + 144) = i.counter+2)
    (keep : MintKeep l j n t) : ChallengeState l i j true (fresh i) m t := by
  refine ⟨hj,written,?_,counter,?_⟩
  · intro k hk
    by_cases eq : k = j
    · subst k
      simpa [stampValue] using stamp
    have area := (challenge_slot v hk).1
    have separate : l.cursor.Disjoint (challengeTable l) :=
      offsets_apart v.state.1 (by decide) (by change 228784+32*136 ≤ 245392; decide)
        (by decide) (by decide)
    have stable : SameBytes n t (challengeSlot l k) := by
      refine ⟨area.1,fun q h => keep q (.inl (.inr (.inr (area.2 q h))))
        (fun a => slots_disjoint v hk hj eq q ⟨h,a⟩) ?_⟩
      intro cursor
      have cell : Within (challengeSlot l k) (challengeTable l) :=
        offset_within (challenge_table v).1.1 (by change k*136+136 ≤ 32*136; omega) (by decide)
      exact separate q ⟨cursor,cell.2 q h⟩
    simpa only [stampValue,true_and,if_neg eq] using
      (stable.word 64 (by change 64+8 ≤ 136; decide)).trans (x.table.table k hk).sent
  · intro q h a b
    exact (keep q (.inl (.inr (.inr h))) (b rfl).1 (b rfl).2).trans
      (x.frame q (.inr (.inr h)) (fun st => v.stackState q ⟨st,h⟩) a)

end Discv5.OnMessagePacket
