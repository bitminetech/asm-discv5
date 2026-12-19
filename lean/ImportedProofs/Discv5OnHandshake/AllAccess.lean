import ImportedProofs.Discv5OnHandshake.Plan

namespace Discv5.OnHandshake.Plan

open SendMessage (Every)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {α : Type} (r : Plan α) {ok : α → Prop}

structure Permissions (ok : α → Prop) : Prop where
  enter : Every ok r.enter
  call : ∀ port, Every ok (r.call port)
  miss : Every ok r.miss
  slot : Every ok r.slot
  count : Every ok r.count
  reserve : Every ok r.reserve
  decoded : Every ok r.decoded
  compare : Every ok r.compare
  supplied : Every ok r.supplied
  lookup : Every ok r.lookup
  cached : Every ok r.cached
  invalid : Every ok r.invalid
  verdict : Every ok r.verdict
  derived : Every ok r.derived
  opened : Every ok r.opened
  consume : ∀ j < 32, Every ok (r.consume j)
  route : Every ok r.route
  leave : Every ok r.leave

def Owned (ok : α → Prop) (xs : List (Part α)) := Every ok (xs.flatMap Part.localOps)

theorem Owned.localStep {ys : List α} {xs : List (Part α)} (h : Every ok ys) (next : Owned ok xs) :
    Owned ok (.native ys :: xs) := h.append next

theorem owned (g : r.Permissions ok) (i : Input) :
    Every ok ((r.parts i).flatMap Part.localOps) := by
  have exit : Owned ok r.exit := by
    unfold Owned Plan.exit
    simp only [List.flatMap_cons,List.flatMap_nil,Part.localOps,List.append_nil]
    exact g.leave
  have invoke (port : Port) {xs} (tail : Owned ok xs) : Owned ok (r.invoke port ++ xs) := by
    exact Owned.localStep (g.call port) tail
  have deliver (src) : Owned ok (r.deliver src) := by
    cases src
    · exact invoke .dispatch exit
    · exact invoke .add (invoke .dispatch exit)
  unfold parts
  apply Owned.localStep g.enter
  apply invoke .probe
  apply Owned.localStep g.miss
  split
  · exact exit
  rename_i j hit
  have bound := (matching hit).1
  have install (src) : Owned ok (r.install j src) :=
    invoke .put (Owned.localStep (g.consume j bound) (Owned.localStep g.route (deliver src)))
  have decrypt (src) (k : SessionKeys) : Owned ok (r.decrypt i j src k) := by
    unfold Plan.decrypt
    apply invoke .openMessage
    apply Owned.localStep g.opened
    split
    · exact install src
    · exact exit
  have derive (src) : Owned ok (r.derive i j src) := by
    unfold Plan.derive
    apply invoke .sender
    apply invoke .recipient
    apply invoke .derive
    apply Owned.localStep g.derived
    split
    · exact decrypt src _
    · exact exit
  have verify (src) : Owned ok (r.verify i j src) := by
    unfold Plan.verify
    apply invoke .verify
    apply Owned.localStep g.invalid
    split
    · exact exit
    · apply Owned.localStep g.verdict
      split
      · exact derive src
      · exact exit
  unfold select
  apply Owned.localStep g.slot
  apply Owned.localStep g.count
  split
  · unfold table
    apply invoke .node
    apply Owned.localStep g.lookup
    split
    · exact exit
    · exact Owned.localStep g.cached (verify _)
  · unfold record
    apply Owned.localStep g.reserve
    apply invoke .decode
    apply Owned.localStep g.decoded
    split
    · unfold compareId
      apply invoke .equal
      apply Owned.localStep g.compare
      split
      · exact exit
      · exact Owned.localStep g.supplied (verify _)
    · exact exit

end Discv5.OnHandshake.Plan
