import ImportedProofs.Discv5HandleMessage.X86_64Recovery

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 530000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


variable {t u : Cpu}

theorem copy_unique
    (left : Copy.X86_64.Completed s t xs) (right : Copy.X86_64.Completed s u ys) :
    t = u ∧ xs = ys := by
  exact left.1.unique right.1 left.2 right.2

end Discv5.HandleMessage.X86_64

namespace Discv5.Requirements.MsgField.X86_64
open X86
open Discv5.Baseline Discv5.Model.MsgField.X86_64

set_option maxRecDepth 38000
set_option maxHeartbeats 650000

private theorem field_return {base dest : Address} {s t u : Cpu}
    {xs ys : List Observation}
    (outside : ∀ site : Fin 16, dest ≠ sitePC base site)
    (left : Replay base s xs t) (endLeft : t.rip = dest)
    (right : Replay base s ys u) (endRight : u.rip = dest) :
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

theorem field_unique {auth : Authority} {s t u : Cpu}
    {xs ys : List Observation} {d : Discv5.Reference.MsgField.Layout}
    (entry : Entry auth s d)
    (left : Completed s t xs) (right : Completed s u ys) : t = u ∧ xs = ys :=
  field_return entry.returnOutside left.1 left.2 right.1 right.2

end Discv5.Requirements.MsgField.X86_64
