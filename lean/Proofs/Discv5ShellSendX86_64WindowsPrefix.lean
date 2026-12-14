import Proofs.Discv5ShellSendX86_64WindowsContract

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 6000

abbrev ChildSegment (s : Cpu) :=
  Discv5.ShellSockaddr.X86_64.Segment .windows (childPC s.rip) (s.rip + 83)

inductive Prefix (api : APIs) (g : Discv5.Zero.X86_64.Grants) (table : DescriptorTable)
    (socket : Socket) (reply : Completion) (s : Cpu) : List Observation → Prop where
  | caller {t trace effects phase} :
    Replay api g table socket s.rip (continuation s) .idle s trace effects phase t →
    Compatible reply effects → Prefix api g table socket reply s trace
  | child {start t trace effects phase events} :
    Replay api g table socket s.rip (continuation s) .idle s trace effects phase start →
    Compatible reply effects → start.rip = childPC s.rip → ChildSegment s start events t →
    Prefix api g table socket reply s (trace ++ events.map Observation.child)

private theorem Replay.remaining {api g table socket base stop p s a b x y q r t u}
    (separate : DisjointPC base api) (reply : Completion)
    (short : Replay api g table socket base stop p s a x q t)
    (full : Replay api g table socket base stop p s b y r u)
    (shortReply : Compatible reply x) (fullReply : Compatible reply y)
    (ret : u.rip = stop) :
    ∃ suffix rest, Replay api g table socket base stop q t suffix rest r u ∧ b = a ++ suffix ∧ y = x ++ rest := by
  induction short generalizing b y r u with
  | empty => exact ⟨_, _, full, rfl, rfl⟩
  | extend edge run ih =>
    cases full with
    | empty => exact (edge.away ret).elim
    | extend next suffix =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := edge.unique separate reply next shortReply.head fullReply.head
      obtain ⟨last, rest, remain, same, sameEffects⟩ := ih suffix shortReply.tail fullReply.tail ret
      exact ⟨last, rest, remain, by rw [same, List.append_assoc], by rw [sameEffects, List.append_assoc]⟩

private theorem segment_length {base stop start mid finish events other}
    (short : Discv5.ShellSockaddr.X86_64.Segment .windows base stop start events mid)
    (long : Discv5.ShellSockaddr.X86_64.Completed .windows base stop start other finish) :
    events.length ≤ other.length := by
  induction short generalizing other finish with
  | nil => simp
  | next _ away fetched _ ih =>
    cases long with
    | returned pc => exact (away pc).elim
    | next _ _ known tail =>
      have same := Option.some.inj (fetched.symm.trans known)
      subst_vars
      exact Nat.succ_le_succ (ih tail)

theorem Prefix.bound {api g table socket act reply s trace t final effects}
    (entry : ScopedEntry api g table socket act s)
    (prefixRun : Prefix api g table socket reply s trace)
    (run : Finished api g table socket s t final effects) (compatible : Compatible reply effects) :
    trace.length ≤ final.length := by
  obtain ⟨_, complete, returned⟩ := run
  cases prefixRun with
  | caller path allowed => exact path.length_prefix (disjointPC entry) reply complete allowed compatible returned
  | child path allowed atChild child =>
    obtain ⟨suffix, _, remain, eq, _⟩ :=
      path.remaining (disjointPC entry) reply complete allowed compatible returned
    have distinct := disjointPC entry
    cases remain with
    | empty =>
      have away := entry.outsideReturns (continuation s) (by simp)
      have valid := entry.textValid (childCode s.rip) (by simp [textRegions])
      have inside : (childCode s.rip).Contains (childPC s.rip) := by
        simpa only [childCode, BitVec.add_zero] using Discv5.Bucket.X86_64.offset_in valid (i := 0) (by change 0 < Discv5.ShellSockaddr.X86_64.Profile.windowsImage.length; decide)
      exact (away.2.2 _ (by simp [textRegions]) (returned ▸ atChild.symm ▸ inside)).elim
    | extend next tail =>
      cases next with
      | instruction site _ _ pc _ _ => exact (distinct.wrapperChild site (pc.symm.trans atChild)).elim
      | send _ sent => exact (distinct.childOS .sendto (atChild.symm.trans sent.2.1)).elim
      | error _ err => exact (distinct.childOS .lastError (atChild.symm.trans err.2.1)).elim
      | child _ _ completed =>
        have bound := segment_length child completed
        rw [eq]
        simp only [List.length_append, List.length_map]
        omega

theorem termination {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (reply : Completion) (ready : Ready socket act reply) :
    ∃ t trace effects, Finished api g table socket s t trace effects ∧ Compatible reply effects ∧
      trace.length ≤ 75 ∧
      (∀ u alternate effectsNext, Finished api g table socket s u alternate effectsNext →
        Compatible reply effectsNext → u = t ∧ alternate = trace ∧ effectsNext = effects) ∧
      (∀ before, Prefix api g table socket reply s before → before.length ≤ 75) := by
  obtain ⟨trace, effects, t, _, completed, fixed, length, _⟩ := returns_canonical entry reply ready
  refine ⟨t, trace, effects, completed, fixed, length, ?_, ?_⟩
  · rintro u alternate other ⟨_, run, ret⟩ compat
    obtain ⟨_, path, stop⟩ := completed
    obtain ⟨eqTrace, eqEffects, _, eqState⟩ :=
      run.unique (disjointPC entry) reply path compat fixed ret stop
    exact ⟨eqState, eqTrace, eqEffects⟩
  · intro before prefixRun
    exact Nat.le_trans (prefixRun.bound entry completed fixed) length

end Discv5.ShellSend.X86_64.Windows
