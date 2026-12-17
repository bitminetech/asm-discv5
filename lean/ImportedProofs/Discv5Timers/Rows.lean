import ImportedProofs.Discv5Timers.Pointers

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

/-- Vacancies are observed anew at each call. At retirement the request
    about to be freed is included even when all slots were occupied. -/
def vacancies (l : Layout) (m : Memory) (release : Option (Fin 32)) :=
  (List.finRange 32).filter fun t => some t == release || marker m l t.val == 0

theorem vacancies_sorted (l : Layout) (m : Memory) (release : Option (Fin 32)) :
    (vacancies l m release).Pairwise (fun a b => a.val < b.val) := by
  apply List.Pairwise.filter
  decide +kernel

theorem vacancies_free (l : Layout) (m : Memory) :
    LookupAdvance.Free l m (vacancies l m none) := by
  refine ⟨vacancies_sorted _ _ _,fun t => ?_⟩
  simp [vacancies]

theorem reclaimed (l : Layout) (m : Memory) (r t : Fin 32) :
    t ∈ vacancies l m (some r) ↔ t = r ∨ marker m l t.val = 0 := by
  simp [vacancies]

/-- Only initialized rows of an active lookup need decoded candidates.
    Occupancy, completion count, queue bounds and vacancies come from
    the state at the instant of the call. -/
structure Row where
  target : LogDistance.NodeId
  candidates : List CandidateInsert.Candidate
  book : LookupAdvance.Peers

def rowInput (l : Layout) (m : Memory) (d : SendMessage.Input) (k : Fin 4)
    (release : Option (Fin 32)) (row : Row) : LookupAdvance.Input :=
  let q := (lookupArea l k).base
  ⟨m.read64 (q+32),k,row.target,m.read64 (q+40),row.candidates,
    vacancies l m release,d.capacity,d.used⟩

structure RowAt (l : Layout) (m : Memory) (k : Fin 4) (row : Row) : Prop where
  bound : row.candidates.length ≤ 16
  target : LookupAdvance.Identified m (lookupArea l k).base row.target
  count : m.read64 ((lookupArea l k).base+48) = BitVec.ofNat 64 row.candidates.length
  peer : ∀ (b : Fin 16) c, row.candidates[b.val]? = some c →
    LookupAdvance.Peer l k b c (row.book b) m
  flags : ∀ (b : Fin 16) c, row.candidates[b.val]? = some c →
    m.read64 ((candidateArea l k b).base+104) = c.state

variable {row : Row}

theorem RowAt.live (h : RowAt l m k row) (d : SendMessage.Input) (release : Option (Fin 32)) :
    Remaining l (rowInput l m d k release row) row.book 0 m :=
  ⟨⟨h.target,rfl,h.count,rfl⟩,h.peer,fun b c _ => h.flags b c⟩

theorem RowAt.valid (h : RowAt l m k row) (d : SendMessage.Input) (release : Option (Fin 32)) :
    (rowInput l m d k release row).Valid := ⟨h.bound,vacancies_sorted _ _ _⟩

def requestAt (l : Layout) (m : Memory) (j : Nat) : Request :=
  let q := request l j
  ⟨m.read8 (q+124),m.read64 (q+128),m.read8 (q+137)⟩

def peerAt (l : Layout) (m : Memory) (j : Nat) : Peer :=
  let q := node l j
  ⟨m.read8 (q+104),m.read8 (q+108),m.read64 (q+128)⟩

def routing (l : Layout) (m : Memory) (j : Nat) : RequestEnd.Peer :=
  let q := node l j
  ⟨m.read8 (q+104),fun b => m.read8 (q+BitVec.ofNat 64 b),
    m.read8 (q+106),m.read8 (q+107),m.read8 (q+105),m.read64 (q+120)⟩

def ending (l : Layout) (m : Memory) (d : SendMessage.Input) (r : Fin 32)
    (k : Fin 4) (row : Row) : RequestEnd.Input :=
  let q := request l r.val
  ⟨q,m.read8 (q+126),(requestAt l m r.val).answered,fun b => m.read8 (q+BitVec.ofNat 64 b),
    d.now,l.state+2096,routing l m,(lookupArea l k).base,rowInput l m d k (some r) row⟩

structure LinkedRow (l : Layout) (m : Memory) (r : Fin 32) (k : Fin 4) (row : Row) : Prop where
  index : m.read8 (request l r.val + 126) = 1 →
    m.read8 (request l r.val + 127) = BitVec.ofNat 8 k.val
  rowAt : m.read8 (request l r.val + 126) = 1 →
    m.read64 ((lookupArea l k).base+32) ≠ 0 → RowAt l m k row

theorem retirement_ready (data : Core m l d) (space : Space l d (reserve l code))
    (ok : LinkedRow l m r k row) :
    RequestEnd.Before l (ending l m d r k row) row.book d (borrow l code) r m := by
  refine ⟨⟨request_base _ _,rfl,rfl,rfl,rfl,rfl,?_⟩,space,data,
    ⟨fun _ _ => rfl,rfl,ok.index⟩,?_,?_,vacancies_sorted _ _ _,reclaimed _ _ _⟩
  · exact fun purpose active => (ok.rowAt purpose active).valid d _
  · intro _ b _
    exact ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact fun purpose => ⟨rfl,fun active => (ok.rowAt purpose active).live d _⟩

end Discv5.Timers
