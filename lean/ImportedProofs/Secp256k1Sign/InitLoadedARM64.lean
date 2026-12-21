import ImportedProofs.Secp256k1Sign.InitBodyTextARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : State}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

structure TextLoans (g : TablePlan p) (label : SeedLabel) (s : State) (a : Config) : Prop where
  first : OpenText p s
  staged : ∀ {d z last tr}, Transaction g label s a d z last tr →
    StageSpace g label a z.front z.table f.base (size p)
  sign : ∀ {d z last tr} (h : Transaction g label s a d z last tr)
    {x} (r : SignLoan p h.run.sign.site x), BorrowedOutside r.grant.scope r.grant.cpu f.base (size p)
  output : OutsideOutput p f.base (size p)

theorem Tail.permissions {ts} (h : Tail p s a t ts) (pos : After f .build s) : KeepsX p s t := by
  obtain ⟨mem,placed,_⟩ := build_check pos
  cases h with
  | rollback => exact KeepsX.same mem
  | published good start copy move next zero fill =>
    have launch : KeepsX p s (publishState s) :=
      KeepsX.same ((placed good).publish_call.2.1.trans mem)
    have advance := launch.trans (move.permissions start.sitePC)
    have clear := advance.trans (KeepsX.same (clear_args _).1.memory)
    have finish := clear.trans (fill.permissions next.sitePC)
    exact finish.trans (KeepsX.same (successful (fill.resume next.sitePC)).2)

theorem Ended.text {ts} (h : Ended p t a u v last ts) (signed : Signed f t a)
    (before : Text p t) (off : OutsideOutput p f.base (size p)) (success : code a = 0) :
    Loaded p (tailAt t u v last) publication := by
  cases h with
  | failed bad => exact False.elim (bad (signed.built.status.trans success))
  | @published u v xs ys good start copy move next zero fill =>
    obtain ⟨mem,placed,_⟩ := build_check signed.pos
    have test : Text p (runDecoded status t) := before.same mem
    have publish : Text p (publishState t) := test.same (placed good).publish_call.2.1
    have clear : Text p (clearState u) := publish.kept
      ((move.permissions start.sitePC).trans (KeepsX.same (clear_args u).1.memory)) (start.outside move off)
    have copied : Text p u :=
      clear.same (clear_args u).1.memory.symm
    have done : Text p (runDecoded ok v) := clear.kept
      ((fill.permissions next.sitePC).trans (KeepsX.same (successful (fill.resume next.sitePC)).2))
      (next.outside fill off)
    have filled : Text p v := done.same (successful (fill.resume next.sitePC)).2.symm
    exact ⟨test,publish,copied,clear,filled,trivial⟩

theorem Transaction.loaded (h : Transaction g label s a d z last tr)
    (tail : Ended p (afterBuild z.sign) a u v last tr.tail) (access : Resources g label s a)
    (text : TextLoans g label s a) :
    Loaded p (journey s a z u v last) (path (route a)) := by
  obtain ⟨start,key⟩ := h.run.front.first.loaded text.first
  obtain ⟨middle,signed⟩ := h.body_text access.stage.front key (text.staged h) (text.sign h)
  let states := journey s a z u v last
  have pref : Loaded p states opening := by
    apply start.changeView
    intro b hb
    simp only [states,journey,(beforeKey_iff b).mpr hb,if_true]
  have mid : Loaded p states body := by
    apply middle.changeView
    intro b hb
    simp only [states,journey,(body_excludes b hb).1,Bool.false_eq_true,if_false,if_pos hb]
  have finish : Loaded p states [.exit] :=
    ⟨signed.kept (h.tail.permissions h.run.sign.signed.pos)
      (h.tail.kept h.run.sign.signed.pos text.output),trivial⟩
  rw [selected h.run.front.scalar]
  split
  · rename_i good
    have pub : Loaded p states publication := by
      apply (tail.text h.run.sign.signed signed text.output good).changeView
      intro b hb
      obtain ⟨key,mid,_⟩ := publication_excludes b hb
      simp only [states,journey,key,Bool.false_eq_true,if_false,if_neg mid]
    exact ((pref.append mid).append pub).append finish
  · exact (pref.append mid).append finish

theorem Recorded.loaded {j xs} (h : Recorded g label s a j xs) (access : Resources g label s a)
    (text : TextLoans g label s a) {b : Block} (member : b ∈ path (route a)) :
    Text p (j b) := by
  cases h with
  | invalid r => exact (r.loaded text.first).get member
  | built run tail => exact (run.loaded tail access text).get member

end Discv5.Init.ARM64
