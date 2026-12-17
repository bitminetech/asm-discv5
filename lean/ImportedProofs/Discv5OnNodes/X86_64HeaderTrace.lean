import ImportedProofs.Discv5OnNodes.X86_64Pairs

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

theorem header_trace (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth c') {op e e'}
    (first : Audit auth c op s e t) (second : Audit auth c' op s' e' t')
    (notVisit : ∀ j x, op ≠ .visit j x)
    (notEnd : op ≠ .retire) : e = e' := by
  obtain ⟨opener,closer⟩ := local_trace same
  cases op with
  | body part =>
    cases first
    cases second
    cases part <;> first | rfl | simp only [localTrace,opener,closer,same.start]
  | totalField =>
    cases first with
    | totalField h a en run =>
      cases second with
      | totalField h' a' en' run' =>
        have pub := totalField_public same h h' a a'
        have eq := links.field.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | totalItem =>
    cases first with
    | totalItem h a data en run =>
      cases second with
      | totalItem h' a' data' en' run' =>
        have pub := totalItem_public same h h' a a' g.origin g'.origin data data'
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
  | recordsField =>
    cases first with
    | recordsField h a en run =>
      cases second with
      | recordsField h' a' en' run' =>
        have pub := recordsField_public same h h' a a'
        have eq := links.field.publicTrace _ _ _ _ _ _ _ _ _ _ en en' pub run run'
        rw [eq,same.start]
  | visit j x => exact False.elim (notVisit j x rfl)
  | retire => exact False.elim (notEnd rfl)

end Discv5.OnNodes.X86_64
