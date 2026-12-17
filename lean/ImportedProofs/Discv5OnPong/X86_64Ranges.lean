import ImportedProofs.Discv5OnPong.Permissions
import ImportedProofs.Discv5OnPong.X86_64Cost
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

theorem range_step {ph op next} (edge : Edge i d ph op next)
    (w : Inv l i d code initial ph s) : InRange l i d op := by
  cases edge with
  | ipKind | notBytes | four | notFour => exact w.2.2.2.2.2.1
  | writePort => exact w.2.2.2.2.2.2.2.2.2.2.changed.room
  | version =>
    obtain ⟨m,res,_⟩ := w.2.2.2.2.2.2.2.2.2
    exact res.changed.room
  | payload => exact w.2.2.2.2.1.live
  | compare | stale =>
    exact (RequestEnd.peer_bound (i := ending l i d (indexOf i)) (peer_present w.2.2.2.2.1)).1
  | _ => trivial

theorem Entry.ranges (g : Entry auth c) {es} (run : Execution c es t) :
    Chain (fun op s e t => Audit auth c op s e t ∧ InRange l i d op) (route i d) initial es t ∧
    ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q := by
  let post := fun ph t => Inv l i d code initial ph t ∧ (ph = .returned → ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q)
  have rules : Rules (Step c) (fun op s e t => Audit auth c op s e t ∧ InRange l i d op)
      (Edge i d) (route i d) initial post := by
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
  obtain ⟨audit,_,final⟩ := (rules.complete (program_path i d)
    ⟨rfl,by intro bad; cases bad⟩).2 _ _ run
  exact ⟨audit,final rfl⟩

end Discv5.OnPong.X86_64
