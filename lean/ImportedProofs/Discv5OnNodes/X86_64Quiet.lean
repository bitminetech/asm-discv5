import ImportedProofs.Discv5OnNodes.X86_64LiveTrace

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem no_calls (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth c')
    (empty : schedule l i.query (reference i) = [])
    {es fs} (left : Execution c es t) (right : Execution c' fs t') : es = fs := by
  have one := (g.complete.2 _ _ left).1
  have two := (g'.complete.2 _ _ right).1
  apply one.agree two
  intro op mem a e v b f w x y
  have absent (value : Action) (hit : op.action l i = some value) : False := by
    have seen : value ∈ (route i).filterMap (Op.action l i) :=
      List.mem_filterMap.mpr ⟨op,mem,hit⟩
    rw [route_order,empty] at seen
    cases seen
  apply header_trace same g g' x y
  · intro j child eq
    subst op
    exact absent _ rfl
  · intro eq
    subst op
    exact absent _ rfl

theorem rejected (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth c') (bad : accept i = none)
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    es = fs ∧ Unchanged l (byteView initial.mem) (byteView t.mem) ∧ Unchanged l (byteView other.mem) (byteView t'.mem) ∧
    es.filterMap Event.action = [] ∧ fs.filterMap Event.action = [] := by
  have empty := rejected_order l bad
  have one := g.complete.2 _ _ left
  have two := g'.complete.2 _ _ right
  have order := order_of_calls (one.1.map (fun _ _ _ _ h => children h))
  have eq := no_calls same g g' empty left right
  rw [route_order,empty] at order
  exact ⟨eq,one.2.2.reject bad,two.2.2.reject bad,order,eq ▸ order⟩

theorem local_events (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    locals es = locals fs := by
  have one := (g.complete.2 _ _ left).1
  have two := (g'.complete.2 _ _ right).1
  obtain ⟨opener,closer⟩ := local_trace same
  have body (part : Local) : localTrace initial l i part = localTrace other l i part := by
    cases part <;> first | rfl | simp only [localTrace,opener,closer,same.start]
  suffices aux : ∀ ops s es t u fs w, Chain (Audit auth c) ops s es t →
      Chain (Audit auth c') ops u fs w → locals es = locals fs from aux _ _ _ _ _ _ _ one two
  intro ops s es t u fs w a b
  induction a generalizing u fs w with
  | nil => cases b; rfl
  | cons first _ ih =>
    cases b with
    | cons second rest =>
      have tail := ih _ _ _ rest
      unfold locals at tail ⊢
      rw [List.flatMap_cons,List.flatMap_cons,tail]
      congr 1
      cases first <;> cases second <;>
        simp only [Event.wrapper,body,same.start]

end Discv5.OnNodes.X86_64
