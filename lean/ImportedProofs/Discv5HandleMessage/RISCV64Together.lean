import ImportedProofs.Discv5HandleMessage.Paired
import ImportedProofs.Discv5HandleMessage.RISCV64LeafPair

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver p base l code d' b' other}

open RequestDispatch (Prefix)
open RLPDecode.RISCV64User (BatchLocalPath)

theorem raw_step (op : Part Access) (s : Machine) (e : Event) (t : Machine)
    (checked : Audit c op s e t) : Step c op s e t := by
  cases checked with
  | native path => exact .native path rfl
  | copy _ _ _ progress => exact .copy progress.2.1
  | field _ _ _ child _ _ => exact .field child
  | handler _ path _ _ _ _ _ _ => exact .handler path
  | decoder progress =>
    obtain ⟨_,_,_,path,_⟩ := progress
    exact .decoder _ (parser_native path)

inductive Paired (c : Driver p base l code d b initial) (c' : Driver p base l code d' b' other) :
    Part Access → Machine × Machine → Event × Event → Machine × Machine → Prop where
  | native {s s' t t' ops} :
      Paired c c' (.native ops) (s,s') (.native ops,.native ops) (t,t')
  | copy {s s' t t' ys payload dst src n}
      (args : Copy.RISCV64.SamePublic s s') :
      Paired c c' (.copy payload dst src n) (s,s') (.copy ys,.copy ys) (t,t')
  | field {s s' t t' ys fields}
      (result : t.regs.get? .x10 = t'.regs.get? .x10) :
      Paired c c' (.field fields) (s,s') (.field ys,.field ys) (t,t')
  | decoder {s s' t t' ys zs body ops v w}
      (left : ops = parseTrace c.pl l body) (right : ops = parseTrace c'.pl l body)
      (len : ys.length = List.length (α := Rlp.Baseline.Event) ops)
      (len' : zs.length = List.length (α := Rlp.Baseline.Event) ops)
      (first : BatchLocalPath c.layout c.ram s (c.cpu s) c.peers ys ops t v)
      (second : BatchLocalPath c'.layout c'.ram s' (c'.cpu s') c'.peers zs ops t' w) :
      Paired c c' (.decode body) (s,s') (.decoder ys,.decoder zs) (t,t')
  | handler {s s' t t' id xs h ys zs} (policy : Policy (HandlerTrace h))
      (chosen : MatchPolicy (base := base) (c.select id xs h s) (c'.select id xs h s') policy)
      (shared : policy.common) (aligned : policy.aligned ys zs)
      (released : policy.released ys zs t t') (timed : policy.timed ys zs) :
      Paired c c' (.handle id xs h) (s,s') (.handler h ys,.handler h zs) (t,t')

def Coupled (c : Driver p base l code d b initial) (c' : Driver p base l code d' b' other)
    (op : Part Access) (start : Machine × Machine) (events : Event × Event) (stop : Machine × Machine) :=
  Audit c op start.1 events.1 stop.1 ∧ Audit c' op start.2 events.2 stop.2 ∧
    Paired c c' op start events stop

theorem pair_one (same : Comparable c c' plaintext offset)
    (op : Part Access) (s s' : Machine) (e f : Event) (t t' : Machine)
    (before : Prefix (Step c) (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial op s)
    (prior : Prefix (Step c') (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) other op s')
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
      have agree := (links.copy.publicTrace _ _ _ _ _ _ _ _ moved.1 moved'.1 args moved.2.1 moved'.2.1).1
      rw [agree]
      exact .copy args
  | field fields query entry child _ _ =>
    cases second with
    | field _ query' entry' child' _ _ =>
      have eq := field_public query query'
      obtain ⟨agree,_,_,result⟩ :=
        links.field.disclosure _ _ _ _ _ _ _ _ _ _ entry entry' eq child child'
      rw [agree]
      exact .field result
  | decoder parsed =>
    cases second with
    | decoder parsed' =>
      obtain ⟨_,a,b,len,len',⟨_,run⟩,⟨_,run'⟩⟩ := parse_public same parsed parsed'
      exact .decoder a b len len' run run'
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
    Chain (Coupled c c') (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList))
      (initial,other) (es.zip fs) (t,t') := by
  have a := (postcondition en left).2.1
  have b := (postcondition en' right).2.1
  rw [← same_parts same] at b
  exact pair_suffix raw_step raw_step (pair_one same) (before := []) rfl (.nil _) (.nil _) a b

end Discv5.HandleMessage.RISCV64
