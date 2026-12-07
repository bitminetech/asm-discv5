import Proofs.Discv5WakeupARM64Stack

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access offset_in)

theorem site_inside {s : State} (entry : FrameEntry s) (i : Site) :
    (callerCode s).Contains (sitePC s.pc i) :=
  offset_in entry.codeValid (by
    change 4 * i.val < 164
    have := i.isLt
    omega)

def BodyExit (s : State) (pc : Address) : Prop :=
  pc = continuation s ∨ ¬ (callerCode s).Contains pc

theorem replay_unique {s initial : State} (entry : FrameEntry s) {a b : State}
    {left right : List Access}
    (one : Replay s.pc (continuation s) initial left a)
    (two : Replay s.pc (continuation s) initial right b)
    (exitA : BodyExit s a.pc) (exitB : BodyExit s b.pc) :
    a = b ∧ left = right := by
  induction one generalizing b right with
  | done current =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next i _ internal pc _ _ =>
      exact False.elim (exitA.elim internal (fun outside => outside (pc.symm ▸ site_inside entry i)))
  | next i live internal pc fetched tail ih =>
    cases two with
    | done => exact False.elim (exitB.elim internal (fun outside => outside (pc.symm ▸ site_inside entry i)))
    | next j _ _ _ other rest =>
      have equalInstruction := Option.some.inj (fetched.symm.trans other)
      rw [← equalInstruction] at rest ⊢
      obtain ⟨same, observations⟩ := ih rest exitA exitB
      exact ⟨same, congrArg (List.cons _) observations⟩

theorem action_outside {s : State} (low : 12192 ≤ s.pc.toNat) :
    ¬ (callerCode s).Contains (actionPC s.pc) := by
  intro within
  have numeric : (actionPC s.pc).toNat = s.pc.toNat - 12192 := BitVec.toNat_sub_of_le low
  change s.pc.toNat ≤ (actionPC s.pc).toNat ∧ _ at within
  omega

end Discv5.Wakeup.ARM64
