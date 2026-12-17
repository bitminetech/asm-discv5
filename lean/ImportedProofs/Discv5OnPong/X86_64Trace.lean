import ImportedProofs.Discv5OnPong.X86_64Scalar
import ImportedProofs.Discv5OnPong.X86_64Pairs
import ImportedProofs.Discv5OnPong.X86_64Nested
namespace Discv5.OnPong.X86_64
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

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem every_trace (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') : es = fs := by
  have one := g.refined left
  have two := g'.refined right
  rw [← same.route_eq] at two
  obtain ⟨opener,closer⟩ := local_trace same
  apply one.agree two
  intro op mem s e v s' e' v' first second
  obtain ⟨first,before⟩ := first
  obtain ⟨second,before'⟩ := second
  cases op with
  | body part =>
    cases first
    cases second
    cases part <;> simp only [localTrace,opener,closer,same.start,same.base_eq]
  | seqField =>
    cases first with
    | seqField h a en run =>
      cases second with
      | seqField h' a' en' run' =>
        have pub := seqField_public same h h' a a'
        have eq := links.field.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | seqItem =>
    cases first with
    | seqItem h a data en run =>
      cases second with
      | seqItem h' a' data' en' run' =>
        have pub := seqItem_public same h h' a a' g.origin g'.origin data data'
        have eq := links.item.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | loadId =>
    cases first with
    | loadId h a en run =>
      cases second with
      | loadId h' a' en' run' =>
        have pub := loadId_public same h h' a a'
        have eq := links.load.publicTrace _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | identify =>
    cases first with
    | identify h a data en run =>
      cases second with
      | identify h' a' data' en' run' =>
        have pub := identify_public same h h' a a' data data'
        have eq := links.lookup.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq.1,same.start]
  | ipField =>
    cases first with
    | ipField h a en run =>
      cases second with
      | ipField h' a' en' run' =>
        have pub := ipField_public same h h' a a'
        have eq := links.field.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | portField =>
    cases first with
    | portField h a en run =>
      cases second with
      | portField h' a' en' run' =>
        have pub := portField_public same h h' a a'
        have eq := links.field.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | portItem =>
    cases first with
    | portItem h a data en run =>
      cases second with
      | portItem h' a' data' en' run' =>
        have pub := portItem_public same h h' a a' g.origin g'.origin data data'
        have eq := links.item.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | reserve =>
    cases first with
    | reserve h a data en run =>
      cases second with
      | reserve h' a' data' en' run' =>
        have pub := reserve_public same h h' a a' data data'
        have eq := links.action.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | copyIP =>
    cases first with
    | copyIP h a data en run =>
      cases second with
      | copyIP h' a' data' en' run' =>
        have pub := copyIP_public same h h' a a' before data data'
        have eq := links.copy.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq.1,same.start]
  | copyId =>
    cases first with
    | copyId h a en run =>
      cases second with
      | copyId h' a' en' run' =>
        have pub := copyId_public same h h' a a'
        have eq := links.copy.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq.1,same.start]
  | retire =>
    cases first with
    | retire h a en run =>
      cases second with
      | retire h' a' en' run' =>
        have eq := retire_trace same h h' en en' run run'
        rw [eq,same.start]
  | find =>
    cases first with
    | find h a data en run =>
      cases second with
      | find h' a' data' en' run' =>
        have pub := find_public same h h' a a' data data'
        have eq := links.find.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq.1,same.start]
  | request =>
    cases first with
    | request h a en run =>
      cases second with
      | request h' a' en' run' =>
        have pub := request_public same h h' g.origin g'.origin before before'
        have eq := links.start.publicTrace _ _ _ _ _ _ _ _ _ _ _ en en' pub _ _ _ _ run run'
        rw [eq,same.start]

end Discv5.OnPong.X86_64
