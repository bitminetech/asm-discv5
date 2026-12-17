import ImportedProofs.Discv5LookupAdvance.Child

namespace Discv5.LookupAdvance
open RequestDispatch
open RequestStart (Allocated vacant)
open SendMessage (Layout)
open Arm64 (Memory)
open PacketEncode (SameBytes)

variable {l : Layout} {i : SendMessage.Input} {m n : Memory} {code : Word → Prop}
  {a : RequestStart.Args} {j : Fin 32}

structure StateAt (l : Layout) (i : SendMessage.Input) (code : Word → Prop)
    (xs : List (Fin 32)) (m : Memory) : Prop where
  space : Space l i code
  data : Core m l i
  room : Free l m xs

def destination (i peer : SendMessage.Input) : SendMessage.Input :=
  { i with peer := peer.peer, destination := peer.destination, padding := peer.padding }

theorem retarget {xs : List (Fin 32)} (h : StateAt l i code xs m) (peer : SendMessage.Input)
    (udp : peer.destination.wellFormed) :
    StateAt l (destination i peer) code xs m := by
  have ready : l.Valid (destination i peer) := {h.space.valid with}
  have space : Space l (destination i peer) code := {h.space with valid := ready}
  have data : Core m l (destination i peer) :=
    {h.data with udp, random := {h.data.random with}}
  exact ⟨space,data,h.room⟩

def nextInput (l : Layout) (a : RequestStart.Args) (i : SendMessage.Input)
    (m : Memory) (xs : List (Fin 32)) : SendMessage.Input :=
  match xs with
  | [] => i
  | _::_ => NodesPack.after (RequestStart.packet l a i m)

def returned (l : Layout) (xs : List (Fin 32)) : Word :=
  match xs with
  | [] => 0
  | j::_ => (record l j.val).base

theorem consume (h : StateAt l i code xs m) (run : RequestStart.Outcome l a i code m n) :
    (RequestStart.reference l a i m).address = returned l xs ∧
    StateAt l (nextInput l a i m xs) code xs.tail n ∧
    (∀ k : Fin 4, SameBytes m n (lookupArea l k)) ∧
    (xs = [] ∧ Reply.SaveFrame l code m n ∨
      ∃ j : Fin 32, xs.head? = some j ∧ Allocated l a i code j m n) := by
  have stable := outcome_lookup h.space run
  rcases run with ⟨full,frame⟩ | ⟨j,step⟩
  · have empty := h.room.full.mp full
    subst xs
    refine ⟨?_,⟨h.space,save_core h.space h.data frame,h.room.preserved h.space frame⟩,
      stable,.inl ⟨rfl,frame⟩⟩
    rw [RequestStart.reference,full]
    rfl
  · cases xs with
    | nil =>
      have full := h.room.full.mpr rfl
      rw [step.selected] at full
      contradiction
    | cons k xs =>
      obtain ⟨same,tail⟩ := h.room.consume step
      subst k
      have valid : l.Valid (NodesPack.after (RequestStart.packet l a i m)) := by
        obtain ⟨u,snap,started⟩ := step.sent
        obtain ⟨s,t,installed,delivered⟩ := started.emitted
        have pkt : RequestStart.packet l a i u = RequestStart.packet l a i m :=
          congrArg (fun w => Wire.packet w i) snap.wire
        rw [← pkt]
        exact {delivered.sent.valid with}
      exact ⟨congrArg RequestStart.Result.address step.result,
        ⟨{h.space with valid},step.nextState,tail⟩,stable,.inr ⟨j,rfl,step⟩⟩

theorem available (h : StateAt l i code xs m) :
    (RequestStart.reference l a i m).address = 0 ↔ xs = [] := by
  rw [RequestStart.returns_zero h.space.valid]
  constructor
  · intro full
    cases xs with
    | nil => rfl
    | cons k ks => exact (full k.val k.isLt ((h.room.2 k).mp (by simp))).elim
  · exact fun empty => RequestStart.busy (h.room.full.mpr empty)

end Discv5.LookupAdvance
