import ImportedProofs.Discv5HandleMessage.Paired
import ImportedProofs.Discv5HandleMessage.ARM64LeafPair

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


variable {other s' t' : State} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver l code d' b' other}

open RequestDispatch (Prefix)

theorem raw_step (op : Part Access) (s : State) (e : Event) (t : State)
    (checked : Audit c op s e t) : Step c op s e t := by
  cases checked with
  | native path => exact .native path rfl
  | copy _ _ _ progress => exact .copy progress.2.1
  | field _ _ _ child _ _ => exact .field child
  | handler _ path _ _ _ _ _ _ => exact .handler path
  | decoder progress =>
    obtain ⟨_,_,path,_⟩ := progress
    exact .decoder path

inductive Paired (c : Driver l code d b initial) (c' : Driver l code d' b' other) :
    Part Access → State × State → Event × Event → State × State → Prop where
  | native {s s' t t' ops} :
      Paired c c' (.native ops) (s,s') (.native ops,.native ops) (t,t')
  | copy {s s' t t' ys payload dst src n}
      (args : Copy.ARM64.PublicEq s s') :
      Paired c c' (.copy payload dst src n) (s,s') (.copy ys,.copy ys) (t,t')
  | field {s s' t t' ys fields}
      (result : t.readReg64 (.gpr 0) = t'.readReg64 (.gpr 0)) :
      Paired c c' (.field fields) (s,s') (.field ys,.field ys) (t,t')
  | decoder {s s' t t' ys body} :
      Paired c c' (.decode body) (s,s') (.decoder ys,.decoder ys) (t,t')
  | handler {s s' t t' id xs h ys zs} (policy : Policy (HandlerTrace h))
      (chosen : MatchPolicy (c.select id xs h s) (c'.select id xs h s') policy)
      (shared : policy.common) (aligned : policy.aligned ys zs)
      (released : policy.released ys zs t t') (timed : policy.timed ys zs) :
      Paired c c' (.handle id xs h) (s,s') (.handler h ys,.handler h zs) (t,t')

def Coupled (c : Driver l code d b initial) (c' : Driver l code d' b' other)
    (op : Part Access) (start : State × State) (events : Event × Event) (stop : State × State) :=
  Audit c op start.1 events.1 stop.1 ∧ Audit c' op start.2 events.2 stop.2 ∧
    Paired c c' op start events stop

theorem pair_one (same : Comparable c c' plaintext offset)
    (op : Part Access) (s s' : State) (e f : Event) (t t' : State)
    (before : Prefix (Step c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial op s)
    (prior : Prefix (Step c') (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) other op s')
    (first : Audit c op s e t) (second : Audit c' op s' f t') :
    Coupled c c' op (s,s') (e,f) (t,t') := by
  refine ⟨first,second,?_⟩
  cases first with
  | native =>
    cases second
    exact .native
  | copy issue _ _ moved =>
    cases second with
    | copy issue' _ _ moved' =>
      have args := copy_public same issue issue'
      have agree := (links.copy.publicTrace _ _ _ _ _ _ moved.1 moved'.1 args moved.2.1 moved'.2.1).1
      rw [agree]
      exact .copy args
  | field fields query entry child _ _ =>
    cases second with
    | field _ query' entry' child' _ _ =>
      have eq := field_public same query query'
      obtain ⟨agree,_,_,result⟩ :=
        links.field.disclosure _ _ _ _ _ _ _ _ entry entry' eq child child'
      rw [agree]
      exact .field result
  | decoder parsed =>
    cases second with
    | decoder parsed' =>
      rw [parse_public same parsed parsed']
      exact .decoder
  | handler entry path _ _ _ _ _ _ =>
    cases second with
    | handler entry' path' _ _ _ _ _ _ =>
      rw [same_parts same] at prior
      obtain ⟨policy,chosen,shared⟩ := same.child _ _ _ _ _ before prior
      obtain ⟨align,release,time⟩ := chosen.checked entry entry' shared _ _ _ _ path path'
      exact .handler policy chosen shared align release time

theorem paired {es fs} (same : Comparable c c' plaintext offset)
    (en : Boundary c plaintext offset) (en' : Boundary c' plaintext offset)
    (left : Execution c plaintext offset es t) (right : Execution c' plaintext offset fs t') :
    Chain (Coupled c c') (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList))
      (initial,other) (es.zip fs) (t,t') := by
  have a := (postcondition en left).2.1
  have b := (postcondition en' right).2.1
  rw [← same_parts same] at b
  exact pair_suffix raw_step raw_step (pair_one same) (before := []) rfl (.nil _) (.nil _) a b

end Discv5.HandleMessage.ARM64
