import ImportedProofs.Discv5OnFindNode.Permissions
import ImportedProofs.Discv5OnFindNode.RISCV64Cost
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

theorem range_step {ph op next} (edge : Edge i ph op next)
    (w : Inv p base l i d code initial ph s) : InRange l i op := by
  cases edge with
  | wrong | list => exact w.2.2.2
  | parse xs ok => exact ⟨xs,ok⟩
  | item _ _ _ child =>
    have fit := child_bounds child
    exact Nat.lt_of_lt_of_le fit.1 fit.2.2
  | duplicate | other => exact Nat.lt_of_lt_of_le w.2 w.1.valid.size
  | insert => exact w.room
  | zero _ _ _ hit | positive _ _ _ _ hit _ =>
    exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose w.1.valid.size
  | self | put => exact w.2
  | skip | member | stale | live => exact w.1.fit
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
    refine ⟨⟨audit,range_step edge w.1⟩,after,?_⟩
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
  obtain ⟨audit,_,final⟩ := (rules.complete (program_path g.origin.before.well)
    ⟨rfl,by intro bad; cases bad⟩).2 _ _ run
  exact ⟨audit,final rfl⟩

end Discv5.OnFindNode.RISCV64
