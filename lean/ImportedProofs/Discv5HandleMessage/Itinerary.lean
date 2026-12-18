import ImportedProofs.Discv5RequestDispatch.Chain
import Proofs.Discv5HandleMessage

namespace Discv5.HandleMessage
open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)

inductive Part (A : Type) where
  | native (trace : List A)
  | copy (payload : Bool) (dst src : BitVec 64) (n : Nat)
  | decode (body : ByteArray)
  | field (fields : List Item)
  | handle (id : ByteArray) (rest : List Item) (h : Handler)

variable {A S E : Type}

def Part.localOps : Part A → List A
  | .native trace => trace
  | _ => []

def messageBody (plaintext : ByteArray) : ByteArray :=
  ⟨plaintext.data.toList.tail.toArray⟩

def messageTag (plaintext : ByteArray) : UInt8 :=
  plaintext.data.toList.headD 0

theorem message_parts (plaintext : ByteArray) (long : 2 ≤ plaintext.size) :
    plaintext.data.toList = messageTag plaintext :: (messageBody plaintext).data.toList ∧
    (messageBody plaintext).size + 1 = plaintext.size ∧
    reference plaintext.data.toList = inspect (messageTag plaintext) (messageBody plaintext) := by
  have len : plaintext.data.toList.length = plaintext.size := Array.length_toList
  unfold messageBody messageTag
  rw [← len]
  generalize plaintext.data.toList = bytes at len ⊢
  match bytes with
  | [] | [_] => simp at len; omega
  | tag :: b :: xs => simp [reference,ByteArray.size]

theorem inspect_long (tag : UInt8) (body : ByteArray) : inspect tag body ≠ .short := by
  unfold inspect
  split
  · simp
  · rename_i item _
    cases item with
    | bytes => simp [classify]
    | list fields =>
      cases fields with
      | nil => simp [classify]
      | cons x xs =>
        cases x with
        | list => simp [classify]
        | bytes => simp only [classify]; split <;> simp

/-- A singleton endpoint for every execution of an instruction sequence.
    The step relation contains only the machine and callee semantics. -/
structure Fixed (step : Part A → S → E → S → Prop) (ops : List (Part A))
    (s : S) (events : List E) (t : S) : Prop where
  run : Chain step ops s events t
  unique : ∀ es u, Chain step ops s es u → u = t ∧ es = events

variable {step : Part A → S → E → S → Prop} {ops more : List (Part A)}
  {s t u : S} {es fs : List E} {op : Part A} {event : E}

theorem Fixed.single (one : step op s event t)
    (only : ∀ e v, step op s e v → v = t ∧ e = event) :
    Fixed step [op] s [event] t := by
  refine ⟨.single one,?_⟩
  intro trace v path
  cases path with
  | cons first tail =>
    cases tail
    obtain ⟨rfl,rfl⟩ := only _ _ first
    exact ⟨rfl,rfl⟩

theorem split_chain (path : Chain step (ops ++ more) s es u) :
    ∃ t xs ys, Chain step ops s xs t ∧ Chain step more t ys u ∧ es = xs ++ ys := by
  induction ops generalizing s es with
  | nil => exact ⟨s,[],es,.nil _,path,rfl⟩
  | cons op ops ih =>
    cases path with
    | cons first tail =>
      obtain ⟨t,xs,ys,left,right,rfl⟩ := ih tail
      exact ⟨t,_,ys,.cons first left,right,rfl⟩

theorem Fixed.append (left : Fixed step ops s es t) (right : Fixed step more t fs u) :
    Fixed step (ops ++ more) s (es ++ fs) u := by
  refine ⟨left.run.append right.run,?_⟩
  intro events v path
  obtain ⟨mid,xs,ys,first,tail,rfl⟩ := split_chain path
  obtain ⟨rfl,rfl⟩ := left.unique _ _ first
  obtain ⟨rfl,rfl⟩ := right.unique _ _ tail
  exact ⟨rfl,rfl⟩

end Discv5.HandleMessage
