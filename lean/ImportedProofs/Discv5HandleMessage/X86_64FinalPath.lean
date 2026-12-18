import ImportedProofs.Discv5HandleMessage.X86_64RouteStep

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}
open Rlp.Reference (Record itemAt)
variable {c : Driver auth l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


/-- Universal over native executions, including all permitted handler runs. -/
def Complete (c : Driver auth l code d b initial) (ops : List (Part Access)) (s : Cpu)
    (post : Cpu → Prop) :=
  (∃ es v, Chain (Step c) ops s es v) ∧
  ∀ es v, Chain (Step c) ops s es v → Chain (Audit c) ops s es v ∧ post v

variable {ops more : List (Part Access)} {es : List Event} {post : Cpu → Prop}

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

def Result (c : Driver auth l code d b initial) (body : ByteArray) (outcome : Decision) (v : Cpu) :=
  OnPing.X86_64.Returned initial v ∧
  ((outcome.dispatch = none ∧ Retained l (byteView initial.mem) (byteView v.mem) ∧
      (∀ id xs, outcome = .identified id xs none → Stored l (byteView v.mem) body id xs)) ∨
   (∃ id xs h t e u, outcome = .identified id xs (some h) ∧
      Offered l code initial t h (c.child h) d b body id xs ∧
      (selectedService c id xs h t).entry ∧ (selectedService c id xs h t).run e u ∧
      (selectedService c id xs h t).result e u ∧ (selectedService c id xs h t).effects e u ∧
      v.mem = u.mem))

def beforeExit (initial : Cpu) (l : Layout) (offset : Nat)
    (body : ByteArray) (outcome : Decision) :=
  headParts initial l offset body outcome ++ fieldParts initial l body outcome

theorem long_parts (notShort : outcome ≠ .short) :
    parts initial l offset body outcome =
      beforeExit initial l offset body outcome ++ [.native (finishTrace initial)] := by
  cases outcome <;> first | rfl | contradiction

theorem handle_parts (hit : outcome = .identified id xs (some h)) :
    beforeExit initial l offset body outcome = handoffParts initial l offset body outcome h ++
      [.handle id xs h,.native (joinTrace initial.rip h)] := by
  rw [hit]
  rfl

theorem finish_drop (o : Origin auth l code d initial plaintext offset)
    (checked : certified c (beforeExit initial l offset body outcome) s)
    (restore : Restorable code initial s)
    (kept : Retained l (byteView initial.mem) (byteView s.mem))
    (rejected : outcome.dispatch = none)
    (stored : ∀ id xs, outcome = .identified id xs none → Stored l (byteView s.mem) body id xs) :
    Complete c (beforeExit initial l offset body outcome ++ [.native (finishTrace initial)])
      initial (Result c body outcome) := by
  obtain ⟨v,finish,same,abi⟩ := restore.finish o
  obtain ⟨_,path⟩ := checked
  apply (path.append (Block.native finish)).complete
  refine ⟨abi,.inl ⟨rejected,?_,?_⟩⟩
  · rw [same]
    exact kept
  · rw [same]
    exact stored

end Discv5.HandleMessage.X86_64
