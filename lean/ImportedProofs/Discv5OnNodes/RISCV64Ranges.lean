import ImportedProofs.Discv5OnNodes.Permissions
import ImportedProofs.Discv5OnNodes.RISCV64Cost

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

theorem range_step (o : Start p base l i d code initial) {ph op next} (edge : Edge i ph op next)
    (w : Inv p base l i d code initial ph s) : InRange l i op := by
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

theorem Entry.ranges (g : Entry c) {es} (run : Execution c es t) :
    Chain (fun op s e t => Audit c op s e t ∧ InRange l i op) (route i) initial es t ∧
    ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q := by
  let post := fun ph t => Inv p base l i d code initial ph t ∧ (ph = .returned → ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q)
  have rules : Rules (Step c) (fun op s e t => Audit c op s e t ∧ InRange l i op)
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

end Discv5.OnNodes.RISCV64
