import ImportedProofs.Discv5HandleMessage.ARM64RouteStep

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


/-- Universal over native executions, including all permitted handler runs. -/
def Complete (c : Driver l code d b initial) (ops : List (Part Access)) (s : State)
    (post : State → Prop) :=
  (∃ es v, Chain (Step c) ops s es v) ∧
  ∀ es v, Chain (Step c) ops s es v → Chain (Audit c) ops s es v ∧ post v

variable {ops more : List (Part Access)} {es : List Event} {post : State → Prop}

theorem Block.complete (path : Block c ops s es t) (done : post t) : Complete c ops s post := by
  refine ⟨⟨_,_,path.fixed.run⟩,?_⟩
  intro trace v execution
  obtain ⟨rfl,rfl⟩ := path.fixed.unique _ _ execution
  exact ⟨path.audited,done⟩

theorem Block.prepend (path : Block c ops s es t) (rest : Complete c more t post) :
    Complete c (ops ++ more) s post := by
  obtain ⟨⟨_,_,last⟩,checked⟩ := rest
  refine ⟨⟨_,_,path.fixed.run.append last⟩,?_⟩
  intro trace v execution
  obtain ⟨middle,xs,ys,first,second,rfl⟩ := split_chain execution
  obtain ⟨rfl,rfl⟩ := path.fixed.unique _ _ first
  obtain ⟨safe,done⟩ := checked _ _ second
  exact ⟨path.audited.append safe,done⟩

def Result (c : Driver l code d b initial) (body : ByteArray) (outcome : Decision) (v : State) :=
  OnPing.ARM64.Returned initial v ∧
  ((outcome.dispatch = none ∧ Retained l initial.mem v.mem ∧
      (∀ id xs, outcome = .identified id xs none → Stored l v.mem body id xs)) ∨
   (∃ id xs h t e u, outcome = .identified id xs (some h) ∧
      Offered l code initial t h (c.child h) d b body id xs ∧
      (selectedService c id xs h t).entry ∧ (selectedService c id xs h t).run e u ∧
      (selectedService c id xs h t).result e u ∧ (selectedService c id xs h t).effects e u ∧
      v.mem = u.mem))

def beforeExit (initial : State) (l : Layout) (offset : Nat)
    (body : ByteArray) (outcome : Decision) :=
  headParts initial l offset body outcome ++ fieldParts initial l body outcome

theorem long_parts (notShort : outcome ≠ .short) :
    parts initial l offset body outcome =
      beforeExit initial l offset body outcome ++ [.native (finishTrace initial)] := by
  cases outcome <;> first | rfl | contradiction

theorem handle_parts (hit : outcome = .identified id xs (some h)) :
    beforeExit initial l offset body outcome = handoffParts initial l offset body outcome h ++
      [.handle id xs h,.native (joinTrace initial.pc h)] := by
  rw [hit]
  rfl

structure ReturnHost (c : Driver l code d b initial) (offset : Nat) (body : ByteArray)
    (outcome : Decision) : Prop where
  restore : ∀ s, Reaches c (beforeExit initial l offset body outcome) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  resume : ∀ id xs h t e u, outcome = .identified id xs (some h) →
    Reaches c (handoffParts initial l offset body outcome h) t →
    (selectedService c id xs h t).run e u →
    (∀ i, u.mem.canExec (sitePC initial.pc i) 4 = true) ∧
    (∀ i, t.mem.canExec (sitePC initial.pc i) 4 = true)

theorem finish_drop (o : Origin l code d initial plaintext offset)
    (checked : certified c (beforeExit initial l offset body outcome) s)
    (restore : Restorable code initial s)
    (kept : Retained l initial.mem s.mem)
    (rejected : outcome.dispatch = none)
    (stored : ∀ id xs, outcome = .identified id xs none → Stored l s.mem body id xs)
    (host : ReturnHost c offset body outcome) :
    Complete c (beforeExit initial l offset body outcome ++ [.native (finishTrace initial)])
      initial (Result c body outcome) := by
  obtain ⟨v,finish,same,abi⟩ := restore.finish o (host.restore s checked.reaches)
  obtain ⟨_,path⟩ := checked
  apply (path.append (Block.native finish)).complete
  refine ⟨abi,.inl ⟨rejected,?_,?_⟩⟩
  · rw [same]
    exact kept
  · rw [same]
    exact stored

end Discv5.HandleMessage.ARM64
