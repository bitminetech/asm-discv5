import ImportedProofs.Discv5NodesPack.Plan
import ImportedProofs.Discv5SendMessage.Accounting

namespace Discv5.NodesPack
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {m n : Memory}

/-- A send always advances the generator. A matching session changes only
    its usage stamp and sequence. Queue growth is conditional on publication. -/
def evolve (up : Option Update) (k : Nat) (s : Session) : Session :=
  match up with
  | none => s
  | some u =>
    if k = u.index then { s with slot := {s.slot with marker := u.used}, counter := u.counter }
    else s

def after (i : Input) : Input :=
  let out := SendMessage.reference i
  { i with start := out.next
           sessions := fun j => evolve out.update j (i.sessions j)
           used := match out.send with | none => i.used | some a => a.reservation.usedAfter }

theorem update_bound {u : Update} (h : (SendMessage.reference i).update = some u) :
    u.index < 256 := by
  cases found : selected i with
  | none => simp [SendMessage.reference,material,found,probe] at h
  | some j =>
    simp [SendMessage.reference,material,found,session] at h
    subst u
    exact selected_bound found

theorem session_frame (v : l.Valid i) (chg : StateChange l m n (SendMessage.reference i).next
    (SendMessage.reference i).update) {d : Region} (inside : Within d l.stateArea)
    (cursor : d.Disjoint l.cursor) (table : d.Disjoint l.sessionArea) : SameBytes m n d := by
  refine ⟨inside.1,?_⟩
  intro q h
  apply chg.other q (inside.2 q h) (fun e => cursor q ⟨h,e⟩)
  cases eq : (SendMessage.reference i).update with
  | none => exact id
  | some u => exact fun e => table q ⟨h,edit_inside v (update_bound eq) e⟩

theorem queue_next (v : l.Valid i) (out : Functional l i m n) :
    (after i).used % 8 = 0 ∧ 24 + (after i).used ≤ i.capacity ∧
      SameBytes m n (atOffset l.actions 0 16) ∧
      (m.read64 (l.actions.base+16) = BitVec.ofNat 64 i.used →
       n.read64 (l.actions.base+16) = BitVec.ofNat 64 (after i).used) := by
  have room : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have head := offset_within (off := 0) (n := 16) v.actions.1 (by omega) (by decide)
  have a := account v out
  by_cases h : Offered i
  · obtain ⟨eq,d⟩ := a.sent h
    have count : (after i).used = (action i).reservation.usedAfter := by simp [after,eq]
    rw [count]
    refine ⟨d.aligned,d.room,⟨head.1,?_⟩, fun _ => d.published.1⟩
    intro q hit
    have prior := a.old
    unfold QueueResult at prior
    rw [eq] at prior
    apply prior.2 q (head.2 q hit)
    · exact fun touch => offsets_apart (off := 0) (n := 16) (other := 16) (size := 8) v.actions.1
        (by decide) (by omega) (by decide) (by decide) q ⟨hit,touch⟩
    · intro touch
      have limit := d.room
      change 24 + (i.used + required i) ≤ i.capacity at limit
      have endPos : 24 + i.used + required i ≤ l.actions.bytes := by rw [v.queue]; omega
      have pos : 0 < required i := by unfold required SendPacket.length SendPacket.dataOffset; omega
      have start := offset_nat v.actions.1 endPos pos
      have low : (atOffset l.actions (24+i.used) (required i)).base.toNat ≤ q.toNat := touch.1
      have high := hit.2
      simp only [atOffset,BitVec.add_zero] at high
      omega
  · obtain ⟨eq,same⟩ := a.skipped h
    have count : (after i).used = i.used := by simp [after,eq]
    rw [count]
    exact ⟨v.aligned.2,v.capacity,same.inside head,fun e => (same.word 16 room).trans e⟩

end Discv5.NodesPack
