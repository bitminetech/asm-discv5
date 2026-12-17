import ImportedProofs.Discv5RequestsResend.Round

namespace Discv5.RequestsResend
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

/-- Each observable send is accounted for at its original position.
    All intervening steps preserve the entire action queue. -/
inductive Releases (l : Layout) (code : Word → Prop) : List Emission → List Emission →
    Memory → Memory → Memory → Memory → Prop where
  | done {s s'} : Releases l code [] [] s s' s s'
  | keep {xs ys s s' u u' t t'}
      (left : SameBytes s u l.actions) (right : SameBytes s' u' l.actions)
      (tail : Releases l code xs ys u u' t t') : Releases l code xs ys s s' t t'
  | send {xs ys s s' u u' t t' i i'} (j : Fin 32)
      (left : Sent (selectSlot l j) i code s u) (right : Sent (selectSlot l j) i' code s' u')
      (allowed : SendMessage.Disclosure (selectSlot l j) i i' u u')
      (tail : Releases l code xs ys u u' t t') :
      Releases l code (⟨j.val,i,SendMessage.reference i⟩::xs)
        (⟨j.val,i',SendMessage.reference i'⟩::ys) s s' t t'

end Discv5.RequestsResend
