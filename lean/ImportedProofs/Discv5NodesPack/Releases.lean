import ImportedProofs.Discv5NodesPack.Order

namespace Discv5.NodesPack
open SendMessage (Layout Input Functional Disclosure)
open NodesSend (Request)
open Arm64 (Memory)

/-- The only published data come from the individual encrypted sends.
    Relate their nonces, admission decisions and action bytes in order. -/
inductive Releases (l : Layout) : List (Request × Input) → List (Request × Input) →
    Memory → Memory → Memory → Memory → Prop where
  | done {s s' t t'} (a : Unchanged l s t) (b : Unchanged l s' t') :
      Releases l [] [] s s' t t'
  | send {g i j is js s s' u u' v v' t t'}
      (a : Unchanged l s u) (b : Unchanged l s' u')
      (left : Functional l i u v) (right : Functional l j u' v')
      (allowed : Disclosure l i j v v')
      (tail : Releases l is js v v' t t') :
      Releases l ((g,i)::is) ((g,j)::js) s s' t t'

theorem Releases.prepend {l : Layout} {is js} {s s' u u' t t' : Memory}
    (a : Unchanged l s u) (b : Unchanged l s' u') (h : Releases l is js u u' t t') :
    Releases l is js s s' t t' := by
  cases h with
  | done x y => exact .done (a.trans x) (b.trans y)
  | send x y left right allowed tail =>
    exact .send (a.trans x) (b.trans y) left right allowed tail

end Discv5.NodesPack
