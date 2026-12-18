import ImportedProofs.Discv5HandleMessage.ARM64Recovery

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 530000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


variable {t u : State}

theorem copy_unique
    (entry : Copy.ARM64.Entry s)
    (left : Copy.ARM64.Completed s t xs) (right : Copy.ARM64.Completed s u ys) :
    t = u ∧ xs = ys := by
  obtain ⟨_,_,_,_,_,_,unique,_⟩ := links.copy.termination s entry
  obtain ⟨a,b⟩ := unique _ _ left
  obtain ⟨c,d⟩ := unique _ _ right
  exact ⟨a.trans c.symm,b.trans d.symm⟩

end Discv5.HandleMessage.ARM64

namespace Discv5.Requirements.MsgField.ARM64
open Arm64
open Discv5.Baseline Discv5.Model.MsgField.ARM64

set_option maxRecDepth 38000
set_option maxHeartbeats 650000

private theorem field_return {base dest : Address} {s t u : State}
    {xs ys : List Observation}
    (outside : ∀ site : Fin 18, dest ≠ sitePC base site)
    (left : Replay base s xs t) (endLeft : t.pc = dest)
    (right : Replay base s ys u) (endRight : u.pc = dest) :
    t = u ∧ xs = ys := by
  induction left generalizing ys u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next slot pc => exact False.elim (outside slot (endLeft.symm.trans pc))
  | @next s t xs slot pc _ fetch _ ih =>
    cases right with
    | done => exact False.elim (outside slot (endRight.symm.trans pc))
    | next other _ _ fetch' tail =>
      have inst := Option.some.inj (fetch.symm.trans fetch')
      rw [← inst] at tail
      obtain ⟨state,trace⟩ := ih endLeft tail endRight
      exact ⟨state,by rw [inst,trace]⟩

theorem field_unique {s t u : State}
    {xs ys : List Observation} {d : Discv5.Reference.MsgField.Layout}
    (entry : Entry s d)
    (left : Completed s t xs) (right : Completed s u ys) : t = u ∧ xs = ys :=
  field_return entry.returnOutside left.1 left.2 right.1 right.2

end Discv5.Requirements.MsgField.ARM64
