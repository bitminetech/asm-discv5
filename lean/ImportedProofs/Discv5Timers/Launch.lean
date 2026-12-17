import ImportedProofs.Discv5Timers.Rows

namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open LookupAdvance (lookupArea candidateArea Remaining StateAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input} {i : Input}
  {j : Nat} {k : Fin 4} {m n : Memory} {r : Fin 32}

def pingArgs (l : Layout) (j : Nat) : RequestStart.Args := ⟨node l j,513,0,0⟩

theorem ping_fields (l : Layout) (j : Nat) :
    (pingArgs l j).kind.setWidth 8 = 1 ∧
    (pingArgs l j).kind.extractLsb' 8 8 = 2 ∧
    (pingArgs l j).pairs = [] := by
  refine ⟨?_,?_,rfl⟩
  · change (513#64).setWidth 8 = 1#8
    decide
  · change (513#64).extractLsb' 8 8 = 2#8
    decide

theorem ping_ready (space : Space (pingLayout l) d (borrow l code))
    (data : Core m (pingLayout l) d) (peer : Node m (node l j) d)
    (hit : oldest i NodeFind.slotCount = some j) :
    RequestStart.EntryData (pingLayout l) (pingArgs l j) d (borrow l code) m := by
  have small := (selected_first hit).1
  exact ⟨space,by change 0 ≤ 3; decide,data,peer,ping_source space.valid small,
    ping_outside space small⟩

def pingResult (l : Layout) (d : SendMessage.Input) (m : Memory) (j : Nat) :=
  RequestStart.reference (pingLayout l) (pingArgs l j) d m

theorem exhausted (v : (pingLayout l).Valid d) (j : Nat) :
    (pingResult l d m j).address = 0 ↔ vacancies l m none = [] := by
  rw [← (vacancies_free l m).full]
  unfold pingResult RequestStart.reference
  cases e : RequestStart.vacant (pingLayout l) m with
  | none => exact ⟨fun _ => e,fun _ => rfl⟩
  | some b =>
    have ne := record_nonzero v (RequestStart.first_free e).1
    exact ⟨fun h => (ne h).elim,fun h => by have bad : some b = none := e.symm.trans h; cases bad⟩

/-- A refresh targets the node's own identifier. Only member rows
    are consulted for public keys and UDP destinations. -/
structure Seed where
  localId : LogDistance.NodeId
  member : Nat → CandidateInsert.Node
  directory : LookupStart.Directory

def seedInput (l : Layout) (m : Memory) (d : SendMessage.Input) (seed : Seed) : LookupStart.Input :=
  ⟨seed.localId,seed.localId,fun b => m.read64 ((lookupArea l b).base+32),
    fun n => ⟨m.read8 (node l n+104),seed.member n⟩,vacancies l m none,d.capacity,d.used⟩

structure SeedAt (l : Layout) (m : Memory) (seed : Seed) : Prop where
  localId : LookupAdvance.Identified m (l.state+72) seed.localId
  peer : ∀ n < NodeFind.slotCount, m.read8 (node l n+104) = 1 →
    LookupStart.NodeAt m (node l n) (seed.member n) ∧
    Node m (node l n) (seed.directory (seed.member n)) ∧
    (seed.directory (seed.member n)).destination.wellFormed

theorem refresh_ready {seed : Seed} (space : Space l d (reserve l code))
    (data : Core m l d) (peers : SeedAt l m seed) :
    LookupStart.Source l (l.state+72) (borrow l code) ∧
    LookupStart.Before l (seedInput l m d seed) seed.directory d (borrow l code) (l.state+72) m := by
  refine ⟨refresh_source space.valid,⟨space,data,vacancies_free _ _⟩,
    ⟨peers.localId,?_,?_⟩,peers.localId,fun _ => rfl⟩
  · intro n _
    change m.read8 ((peerHead l n).base+104) = m.read8 (node l n+104)
    rw [node_base]
  · intro n lt live
    have h := peers.peer n lt live
    rw [node_base] at h
    exact h

/-- An idle lookup has no initialized candidate payload. Clearing this
    view avoids using its previous occupants to bound the next scan. -/
def currentRow (l : Layout) (m : Memory) (k : Fin 4) (row : Row) : Row :=
  if m.read64 ((lookupArea l k).base+32) = 0 then {row with candidates := []} else row

def advanceInput (l : Layout) (m : Memory) (d : SendMessage.Input) (k : Fin 4) (row : Row) :=
  rowInput (advanceLayout l) m d k none (currentRow l m k row)

theorem advance_ready {row : Row}
    (space : Space (advanceLayout l) d (LookupAdvance.loan (advanceLayout l) (borrow l code)))
    (data : Core m (advanceLayout l) d)
    (live : m.read64 ((lookupArea l k).base+32) ≠ 0 → RowAt (advanceLayout l) m k row) :
    let a := advanceInput l m d k row
    a.Valid ∧ StateAt (advanceLayout l) d (LookupAdvance.loan (advanceLayout l) (borrow l code)) a.free m ∧
    m.read64 ((lookupArea (advanceLayout l) a.lookup).base+32) = a.active ∧
    (a.active ≠ 0 → Remaining (advanceLayout l) a row.book 0 m) ∧
    d.capacity = a.capacity ∧ d.used = a.used := by
  refine ⟨?_,⟨space,data,vacancies_free _ _⟩,rfl,?_,rfl,rfl⟩
  · unfold advanceInput currentRow
    split
    · exact ⟨Nat.zero_le _,vacancies_sorted _ _ _⟩
    · exact (live (by assumption)).valid _ _
  · intro enabled
    have h : m.read64 ((lookupArea l k).base+32) ≠ 0 := enabled
    rw [advanceInput,currentRow,if_neg h]
    exact (live h).live _ _

end Discv5.Timers
