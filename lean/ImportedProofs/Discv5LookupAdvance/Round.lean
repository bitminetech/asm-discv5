import ImportedProofs.Discv5LookupAdvance.Feed

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open RequestStart (Allocated Outcome)
open PacketEncode (SameBytes)

def trial (i : Input) (p : Progress) (c : Candidate) := attempt i c p.free.head?

def parameters (l : Layout) (i : Input) (r : Fin 16) (c : Candidate) :=
  args l i.lookup r (LookupDistances.reference i.target c.peer.id)

def selectedInput (l : Layout) (i : Input) (peers : Peers) (initial : Memory) (d : SendMessage.Input)
    (p : Progress) (r : Fin 16) :=
  destination (feed l i peers initial d p.prior).transport (peers r)

inductive History (l : Layout) (i : Input) (peers : Peers) (initial : Memory)
    (d : SendMessage.Input) (code : Word → Prop) : Orders → Memory → Prop where
  | start {m} (save : SaveFrame l code initial m) : History l i peers initial d code [] m
  | temporary {m n orders} (past : History l i peers initial d code orders m)
      (frame : Temporary l code m n) : History l i peers initial d code orders n
  | issue {m n t u} (p : Progress) (r : Fin 16) (c : Candidate)
      (here : i.candidates[r.val]? = some c) (fresh : eligible c = true)
      (past : History l i peers initial d code p.prior m)
      (setup : Temporary l code m n)
      (result : (p.free = [] ∧ RequestStart.vacant l n = none ∧
          Reply.SaveFrame l (loan l code) n t ∧ u = t) ∨
        ∃ j : Fin 32, p.free.head? = some j ∧
          Allocated l (parameters l i r c) (selectedInput l i peers initial d p r) (loan l code) j n t ∧
          Marked l (loan l code) i.lookup r t u) :
      History l i peers initial d code (p.prior ++ [(r.val,trial i p c)]) u

structure Round (l : Layout) (i : Input) (peers : Peers) (initial : Memory)
    (d : SendMessage.Input) (code : Word → Prop) (p : Progress) (pos : Nat) (m : Memory) : Prop where
  state : StateAt l (feed l i peers initial d p.prior).transport (loan l code) p.free m
  index : Current l m (feed l i peers initial d p.prior)
  table : Remaining l i peers pos m
  history : History l i peers initial d code p.prior m

variable {l : Layout} {i : Input} {peers : Peers} {code : Word → Prop}
  {initial m n t : Memory} {d : SendMessage.Input} {p : Progress} {pos : Nat}
  {r : Fin 16} {c : Candidate}

theorem Round.start (s : StateAt l d (loan l code) i.free initial)
    (data : Remaining l i peers 0 initial) (save : SaveFrame l code initial m) :
    Round l i peers initial d code (beginSearch i) 0 m := by
  have same := save.same s.space
  have now : Current l initial (initialFeed l initial d) := ⟨rfl,rfl⟩
  exact ⟨same.next s,now.stable same s.space.valid,
    data.keep ((same.state s.space.valid).inside (lookup_inside s.space.valid i.lookup)),.start save⟩

theorem Round.keep (h : Round l i peers initial d code p pos m) (frame : Temporary l code m n) :
    Round l i peers initial d code p pos n := by
  have same := frame.same h.state.space
  have v := h.state.space.valid
  exact ⟨same.next h.state,h.index.stable same v,
    h.table.keep ((same.state v).inside (lookup_inside v i.lookup)),.temporary h.history frame⟩

theorem Round.skip (h : Round l i peers initial d code p pos m) :
    Round l i peers initial d code p (pos+1) m :=
  ⟨h.state,h.index,h.table.skip,h.history⟩

theorem Round.defer (h : Round l i peers initial d code p pos m) :
    Round l i peers initial d code p.defer (pos+1) m :=
  ⟨h.state,h.index,h.table.skip,h.history⟩

theorem Round.select (h : Round l i peers initial d code p r.val m)
    (here : i.candidates[r.val]? = some c) :
    StateAt l (selectedInput l i peers initial d p r) (loan l code) p.free m ∧
      RequestStart.EntryData l (parameters l i r c) (selectedInput l i peers initial d p r)
        (loan l code) m := by
  have peer := h.table.peer r c here
  have data := retarget h.state (peers r) peer.udp
  exact ⟨data,request_data data.space data.data i.lookup r i.target c.peer.id ⟨peer.node.peer,peer.node.endpoint⟩⟩

theorem History.empty {orders : Orders} (h : History l i peers initial d code orders m)
    (quiet : orders = []) (g : Space l d (loan l code)) :
    Unchanged l initial m := by
  induction h with
  | start save => exact save.same g
  | temporary past frame ih => exact fun q hit => (frame.same g q hit).trans (ih quiet q hit)
  | issue => simp at quiet

end Discv5.LookupAdvance
