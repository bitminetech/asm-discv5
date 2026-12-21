import ImportedProofs.Secp256k1Sign.InitMiddleX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 49000
set_option maxHeartbeats 4800000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : Cpu}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

theorem Ended.publish {ts} (h : Ended p t a u v last ts) (signed : Signed f t a)
    (success : code a = 0) :
    Positions p s a (tailAt t u v last) publication := by
  cases h with
  | failed bad => exact False.elim (bad (signed.built.status.trans success))
  | published good start copy move next zero fill =>
    have pos := (build_check signed.pos p.leavePC).2.1 good
    exact ⟨pos,start.sitePC,move.resume start.sitePC,next.sitePC,fill.resume next.sitePC,trivial⟩

theorem Positions.changeView {j k : Journey} {xs : List Block} (h : Positions p s a j xs)
    (eq : ∀ b ∈ xs, k b = j b) : Positions p s a k xs := by
  induction xs with
  | nil => trivial
  | cons b bs ih =>
    rw [Positions] at h ⊢
    rw [eq b List.mem_cons_self]
    exact ⟨h.1,ih h.2 (fun _ hi => eq _ (List.mem_cons_of_mem _ hi))⟩

theorem Transaction.positions (h : Transaction g label s a d z last tr)
    (tail : Ended p (afterBuild z.sign) a u v last tr.tail) (access : Resources g label s a) :
    Positions p s a (journey s a z u v last) (path (route a)) := by
  let states := journey s a z u v last
  have pref : Positions p s a states opening := by
    apply h.run.front.first.located.changeView
    intro b hb
    simp only [states,journey,(beforeKey_iff b).mpr hb,if_true]
  have mid : Positions p s a states body := by
    apply (h.middle access.stage.front).changeView
    intro b hb
    simp only [states,journey,(body_excludes b hb).1,Bool.false_eq_true,if_false,if_pos hb]
  have close : Closing f last (code a) := by
    exact Eq.mp (congrArg (Closing f last) h.run.sign.signed.built.status) h.post.ready
  have finish : Positions p s a states [.exit] :=
    ⟨⟨close,h.result access⟩,trivial⟩
  rw [selected h.run.front.scalar]
  split
  · rename_i good
    have pub : Positions p s a states publication := by
      apply (tail.publish (s := s) h.run.sign.signed good).changeView
      intro b hb
      obtain ⟨key,mid,_⟩ := publication_excludes b hb
      simp only [states,journey,key,Bool.false_eq_true,if_false,if_neg mid]
    exact ((pref.append mid).append pub).append finish
  · exact (pref.append mid).append finish

theorem Recorded.located {j xs} (h : Recorded g label s a j xs) (access : Resources g label s a)
    {b : Block} (member : b ∈ path (route a)) :
    Located p s a (j b) b := by
  cases h with
  | invalid r => exact (r.positions access.stage.front).get member
  | built run tail => exact (run.positions tail access).get member

end Discv5.Init.X86_64
