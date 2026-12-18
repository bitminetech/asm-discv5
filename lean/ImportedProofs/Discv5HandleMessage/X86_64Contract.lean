import ImportedProofs.Discv5HandleMessage.X86_64Guards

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


variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver auth l code d' b' other}

def Event.invoked : Event → Option Handler
  | .handler h _ => some h
  | _ => none

def scheduled : Part Access → Option Handler
  | .handle _ _ h => some h
  | _ => none

theorem calls {es ops} (path : Chain (Audit c) ops s es t) :
    es.filterMap Event.invoked = ops.filterMap scheduled := by
  induction path with
  | nil => rfl
  | cons first _ ih =>
    rw [List.filterMap_cons,List.filterMap_cons,ih]
    cases first <;> rfl

theorem scheduled_calls (decision : Decision) :
    (parts initial l offset body decision).filterMap scheduled = decision.dispatch.toList := by
  cases decision with
  | identified id xs target => cases target <;> rfl
  | _ => rfl

structure Protected (c : Driver auth l code d b initial) (plaintext : ByteArray) (offset : Nat)
    (es : List Event) (t : Cpu) : Prop where
  audit : Chain (Audit c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es t
  mapped : LocalSafety auth l initial (es.flatMap Event.localOps)
  children : Chain (Guard c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es t
  stackBound : ∀ h, h ∈ es.filterMap Event.invoked →
    (childLayout l (c.child h)).Valid d ∧ FrameAt (frame (childLayout l (c.child h)) h) (stack initial).base

theorem invocations {es} (env : Boundary c plaintext offset) (path : Execution c plaintext offset es t) :
    es.filterMap Event.invoked = (reference plaintext.data.toList).dispatch.toList :=
  (calls (postcondition env path).2.1).trans (scheduled_calls _)

theorem protection {es} (env : Boundary c plaintext offset) (path : Execution c plaintext offset es t) :
    Protected c plaintext offset es t := by
  obtain ⟨_,audit,_,_,safe⟩ := postcondition env path
  refine ⟨audit,safe,audit.map guarded,?_⟩
  intro h hit
  rw [invocations env path,Option.mem_toList] at hit
  by_cases long : 2 ≤ plaintext.size
  · exact (env.dispatch long).room h hit
  · have small : plaintext.data.toList.length < 2 := by
      rw [Array.length_toList]
      exact Nat.lt_of_not_ge long
    rw [short small] at hit
    contradiction

structure Settlement (c : Driver auth l code d b initial) (plaintext : ByteArray) (offset : Nat)
    (es : List Event) (t : Cpu) : Prop where
  result : Result c (messageBody plaintext) (reference plaintext.data.toList) t
  children : Chain (Audit c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es t
  order : es.filterMap Event.invoked = (reference plaintext.data.toList).dispatch.toList
  selection : 2 ≤ plaintext.size → ∀ h, h ∈ es.filterMap Event.invoked ↔
    handler (messageTag plaintext) = some h ∧ ∃ id rest,
      EthLib.Serialization.Rlp.decode (messageBody plaintext) = .ok (.list (.bytes id :: rest)) ∧
      id.size ≤ EthLib.Networking.Discv5.MAX_REQUEST_ID_SIZE

theorem settled {es} (env : Boundary c plaintext offset) (path : Execution c plaintext offset es t) :
    Settlement c plaintext offset es t := by
  obtain ⟨result,audit,_⟩ := postcondition env path
  refine ⟨result,audit,invocations env path,?_⟩
  intro long h
  rw [invocations env path,Option.mem_toList,(message_parts plaintext long).2.2]
  exact dispatch_iff

structure Disclosure (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other)
    (plaintext : ByteArray) (offset : Nat) (es fs : List Event) (t t' : Cpu) : Prop where
  left : Settlement c plaintext offset es t
  right : Settlement c' plaintext offset fs t'
  sameLength : es.length = fs.length
  wrapper : es.flatMap Event.localOps = fs.flatMap Event.localOps
  children : Chain (Coupled c c') (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) (initial,other) (es.zip fs) (t,t')

theorem disclose {es fs} (same : Comparable c c' plaintext offset)
    (en : Boundary c plaintext offset) (en' : Boundary c' plaintext offset)
    (left : Execution c plaintext offset es t) (right : Execution c' plaintext offset fs t') :
    Disclosure c c' plaintext offset es fs t t' := by
  have a := settled en left
  have b := settled en' right
  refine ⟨a,b,?_,?_,paired same en en' left right⟩
  · rw [a.children.length,b.children.length,same_parts same]
  · rw [audited_local a.children,audited_local b.children,same_parts same]

end Discv5.HandleMessage.X86_64
