import ImportedProofs.Discv5OnNodes.RISCV64Pairs

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem header_trace (same : Comparable c c')
    (g : Entry c) (g' : Entry c') {op e e'}
    (first : Audit c op s e t) (second : Audit c' op s' e' t')
    (notVisit : ∀ j x, op ≠ .visit j x)
    (notEnd : op ≠ .retire) : e = e' := by
  obtain ⟨opener,closer⟩ := local_trace same
  cases op with
  | body part =>
    cases first
    cases second
    cases part <;> first | rfl | simp only [localTrace,opener,closer]
  | totalField =>
    cases first with
    | totalField h a en run =>
      cases second with
      | totalField h' a' en' run' =>
        have pub := totalField_public same h h' a a'
        have eq := links.field.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq]
  | totalItem =>
    cases first with
    | totalItem h a data en run =>
      cases second with
      | totalItem h' a' data' en' run' =>
        have pub := totalItem_public same h h' a a' g.origin g'.origin data data'
        have eq := links.item.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq]
  | loadId =>
    cases first with
    | loadId h a en run =>
      cases second with
      | loadId h' a' en' run' =>
        have pub := loadId_public same h h' a a'
        have eq := links.load.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq]
  | identify =>
    cases first with
    | identify h a data en run =>
      cases second with
      | identify h' a' data' en' run' =>
        have pub := identify_public same h h' a a' data data'
        have eq := links.lookup.publicTrace _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq.1]
  | recordsField =>
    cases first with
    | recordsField h a en run =>
      cases second with
      | recordsField h' a' en' run' =>
        have pub := recordsField_public same h h' a a'
        have eq := links.field.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq]
  | visit j x => exact False.elim (notVisit j x rfl)
  | retire => exact False.elim (notEnd rfl)

end Discv5.OnNodes.RISCV64
