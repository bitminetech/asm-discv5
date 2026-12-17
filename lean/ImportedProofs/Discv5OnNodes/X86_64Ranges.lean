import ImportedProofs.Discv5OnNodes.Permissions
import ImportedProofs.Discv5OnNodes.X86_64Cost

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

theorem range_step (o : Start l i d code initial) {ph op next} (edge : Edge i ph op next)
    (w : Inv l i d code initial ph s) : InRange l i op := by
  cases edge with
  | kind | notList => exact field_present o w.2.2.2.2.2.1
  | select | notLookup | activate => exact w.2.2.1.index
  | prepare =>
    exact o.before.decoded.field_nonzero o.before.valid (r := 2)
      (entries_iff.mp (accepted w.2.2.1).2.2.1)
  | advance _ _ hit => exact hit.bounds.1.trans_le hit.bounds.2.2
  | known | hasTotal | setLimit => exact w.2.1.choose_spec.1.selected.index
  | increase | complete | extend => exact w.2.1.1.choose_spec.1.selected.index
  | _ => trivial

theorem Entry.ranges (g : Entry auth c) {es} (run : Execution c es t) :
    Chain (fun op s e t => Audit auth c op s e t ∧ InRange l i op) (route i) initial es t ∧
    ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q := by
  let post := fun ph t => Inv l i d code initial ph t ∧ (ph = .returned → ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q)
  have rules : Rules (Step c) (fun op s e t => Audit auth c op s e t ∧ InRange l i op)
      (Edge i) (route i) initial post := by
    intro ph op next edge s before w
    have h := g.rules _ _ _ edge _ before w.1
    refine ⟨h.1,?_⟩
    intro e u path
    obtain ⟨audit,after⟩ := h.2 _ _ path
    refine ⟨⟨audit,range_step g.origin edge w.1⟩,after,?_⟩
    intro last
    subst next
    cases edge
    cases audit with
    | body restore =>
      have pin := w.1.1
      intro q hit
      rw [restore rfl]
      exact (pin.frame q (.inl hit)).trans
        (g.origin.save.keep g.origin.envelope q hit)
  obtain ⟨audit,_,final⟩ := (rules.complete (program_path i)
    ⟨rfl,by intro bad; cases bad⟩).2 _ _ run
  exact ⟨audit,final rfl⟩

end Discv5.OnNodes.X86_64
