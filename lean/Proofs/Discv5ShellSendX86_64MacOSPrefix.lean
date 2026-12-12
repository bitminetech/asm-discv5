import Proofs.Discv5ShellSendX86_64MacOSCommute

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 6000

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
    (short : Discv5.ShellSockaddr.X86_64.Segment .macos base stop start events mid)
    (long : Discv5.ShellSockaddr.X86_64.Completed .macos base stop start other finish) :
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
        simpa only [childCode, BitVec.add_zero] using Discv5.Bucket.X86_64.offset_in valid (i := 0) (by change 0 < Discv5.ShellSockaddr.X86_64.Profile.macosImage.length; decide)
      exact (away.2.2 _ (by simp [textRegions]) (returned ▸ atChild.symm ▸ inside)).elim
    | extend next tail =>
      cases next with
      | instruction site _ _ pc _ _ => exact (distinct.wrapperChild site (pc.symm.trans atChild)).elim
      | send _ sent =>
        cases sent with
        | returns _ pc => exact (distinct.childOS .sendto (atChild.symm.trans pc)).elim
      | errno _ err =>
        cases err with
        | returns pc => exact (distinct.childOS .errno (atChild.symm.trans pc)).elim
      | child _ _ completed =>
        have bound := segment_length child completed
        rw [eq]
        simp only [List.length_append, List.length_map]
        omega

theorem Handoff.nonempty {api g table socket endpoint payload s trace reason}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (handoff : Handoff api g table socket s trace reason) :
    (datagramLayout socket endpoint).length ≠ 0 := by
  intro empty
  obtain ⟨_, t, finish, _, _, _⟩ := rejects_address_family entry empty
  obtain ⟨_, path, returned⟩ := finish
  cases handoff with
  | atSend run away native =>
    cases native with
    | cancelled _ _ pc =>
      have disjoint := disjointPC entry
      obtain ⟨_, e, rest, _, effects⟩ := run.remaining disjoint (.rejected 0) path
        (by simp [Compatible]) (by simp [Compatible]) returned
      have noEffects : e = [] := by simpa using effects.symm
      have allowed : Compatible (.rejected 0) e := by simp [noEffects, Compatible]
      cases rest with
      | empty => exact away returned
      | extend next _ => exact invalid_reply_cut disjoint pc next allowed.head

end Discv5.ShellSend.X86_64.MacOS
