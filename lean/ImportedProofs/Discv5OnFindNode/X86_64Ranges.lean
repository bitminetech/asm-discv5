import ImportedProofs.Discv5OnFindNode.Permissions
import ImportedProofs.Discv5OnFindNode.X86_64Cost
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

theorem range_step {ph op next} (edge : Edge i ph op next)
    (w : Inv l i d code initial ph s) : InRange l i op := by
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

end Discv5.OnFindNode.X86_64
