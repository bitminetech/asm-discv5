import ImportedProofs.Discv5OnFindNode.X86_64Scalar
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

variable {auth' : MsgFinish.X86_64.Authority}

theorem every_trace (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth' c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') : es = fs := by
  have one := (g.complete.2 _ _ left).1
  have two := (g'.complete.2 _ _ right).1
  obtain ⟨opener,closer⟩ := local_trace same
  apply one.agree two
  intro op mem s e v s' e' v' first second
  cases op with
  | body part =>
    cases first
    cases second
    cases part <;> simp only [localTrace,opener,closer,same.start]
  | field =>
    cases first with
    | field h a en run =>
      cases second with
      | field h' a' en' run' =>
        have pub := field_public same h h' a a'
        have eq := links.field.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | item j z =>
    cases first with
    | item h a valid stable en run =>
      cases second with
      | item h' a' valid' stable' en' run' =>
        have pub := item_public same h h' a a' g.origin g'.origin valid stable stable'
        have eq := links.item.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | distance j =>
    cases first with
    | distance h a en run =>
      cases second with
      | distance h' a' en' run' =>
        have pub := distance_public same h h' a a'
        have eq := links.distance.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | measure =>
    cases first with
    | @measure _ u _ _ h a en run =>
      cases second with
      | @measure _ u' _ _ h' a' en' run' =>
        have pub := measure_public same h h'
        have eq := links.pack.publicTrace
          auth auth' l d d' _ (borrow l code) c.measure c'.measure u u' 0 en en' pub _ _ _ _ run run'
        rw [eq,same.start]
  | send =>
    cases first with
    | @send _ u _ _ h a _ en run =>
      cases second with
      | @send _ u' _ _ h' a' _ en' run' =>
        have pub := send_public same h h'
        have eq := links.pack.publicTrace
          auth auth' l d d' _ (borrow l code) c.send c'.send u u' 1 en en' pub _ _ _ _ run run'
        rw [eq,same.start]

end Discv5.OnFindNode.X86_64
