import Proofs.Discv5ShellSendARM64MacOSContract

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

set_option maxRecDepth 6500

structure DistinctPC (base : Address) (loader : Loader) : Prop where
  callerChild : ∀ i : Site, sitePC base i.val ≠ childBase base
  callerLoader : ∀ i : Site, ∀ r ∈ loaderCode base, ¬r.Contains (sitePC base i.val)
  childLoader : ∀ r ∈ loaderCode base, ¬r.Contains (childBase base)
  callerForeign : ∀ i : Site, ∀ p ∈ [loader.api .sendto, loader.api .errno, loader.binder], sitePC base i.val ≠ p
  childForeign : ∀ p ∈ [loader.api .sendto, loader.api .errno, loader.binder], childBase base ≠ p
  loaderForeign : ∀ r ∈ loaderCode base, ∀ p ∈ [loader.api .sendto, loader.api .errno, loader.binder], ¬r.Contains p
  sendError : loader.api .sendto ≠ loader.api .errno
  sendBinder : loader.api .sendto ≠ loader.binder
  errorBinder : loader.api .errno ≠ loader.binder

theorem distinctPC {loader table socket act s} (entry : Entry loader table socket act s) :
    DistinctPC s.pc loader := by
  have caller (i : Site) : (code s).Contains (sitePC s.pc i.val) := by
    apply offset_in entry.codeValid
    change 4 * i.val < 164
    have := i.isLt
    omega
  have child : (childCode s).Contains (childBase s.pc) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      offset_in entry.childCodeValid (i := 0) (by change 0 < 164; decide)
  have foreign (p : Address) (listed : p ∈ [loader.api .sendto, loader.api .errno, loader.binder])
      (r : Region) (member : r ∈ executableRegions s) : ¬r.Contains p :=
    (entry.executableReturns p (List.mem_cons_of_mem _ listed)).2.2 r member
  have regions := entry.disjointLoader
  simp only [executableRegions, List.cons_append, List.pairwise_cons] at regions
  have distinct := entry.distinctReturns
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, distinct.2.1.1, distinct.2.1.2, distinct.2.2.1⟩
  · intro i same
    exact regions.1 _ (by simp) _ (caller i) (same ▸ child)
  · intro i r mem
    exact regions.1 _ (by simp [mem]) _ (caller i)
  · intro r mem
    exact regions.2.1 _ (by simp [mem]) _ child
  · intro i p listed same
    exact foreign p listed (code s) (by simp [executableRegions]) (same ▸ caller i)
  · intro p listed same
    exact foreign p listed (childCode s) (by simp [executableRegions]) (same ▸ child)
  · intro r mem p listed
    exact foreign p listed r (by simp [executableRegions, mem])

private theorem bindingNames {base : Address} {name other : Import}
    (eq : lazyResume base name = lazyResume base other) : name = other := by
  cases name <;> cases other <;> try rfl
  all_goals
    unfold lazyResume sitePC at eq
    exact ((show (BitVec.ofNat 64 (4 * 30)) ≠ BitVec.ofNat 64 (4 * 32) by decide)
      ((BitVec.add_right_inj base).mp (by first | exact eq | exact eq.symm))).elim

private theorem sameInstruction {m : Memory} {base pc : Address} {a b : Instr}
    (first : (program base).fetchMem m pc = some a)
    (second : (program base).fetchMem m pc = some b) : a = b :=
  Option.some.inj (first.symm.trans second)

theorem Replay.unique {env base stop loader phase initial s t trace other sent effects final past}
    (disjoint : DistinctPC base loader)
    (first : Replay env loader base stop phase initial trace sent final s)
    (second : Replay env loader base stop phase initial other effects past t)
    (endFirst : s.pc = stop) (endSecond : t.pc = stop) :
    s = t ∧ trace = other ∧ sent = effects ∧ final = past := by
  induction first generalizing t other effects past with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl, rfl, rfl⟩
    | step _ _ away _ _ _ => exact (away endFirst).elim
    | loaderStep _ _ away _ _ _ _ => exact (away endFirst).elim
    | child _ away _ _ => exact (away endFirst).elim
    | bind _ _ away _ _ _ => exact (away endFirst).elim
    | send _ away _ _ _ _ _ => exact (away endFirst).elim
    | errno _ away _ _ _ => exact (away endFirst).elim
  | step i _ away atA fetch _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step _ _ _ _ fetched later =>
      cases sameInstruction fetch fetched
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
    | loaderStep r _ _ member inside _ _ =>
      exact (disjoint.callerLoader i r member (atA ▸ inside)).elim
    | child start _ _ _ => exact (disjoint.callerChild i (atA.symm.trans start)).elim
    | bind _ _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atA.symm.trans atB)).elim
    | send _ _ atB _ _ _ _ => exact (disjoint.callerForeign i _ (by simp) (atA.symm.trans atB)).elim
    | errno _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atA.symm.trans atB)).elim
  | loaderStep r _ away mem inside fetch _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step j _ _ atB _ _ => exact (disjoint.callerLoader j r mem (atB ▸ inside)).elim
    | loaderStep _ _ _ _ _ fetched later =>
      cases sameInstruction fetch fetched
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
    | child start _ _ _ => exact (disjoint.childLoader r mem (start ▸ inside)).elim
    | bind _ _ _ atB _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atB ▸ inside)).elim
    | send _ _ atB _ _ _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atB ▸ inside)).elim
    | errno _ _ atB _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atB ▸ inside)).elim
  | child pc away doneFirst _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step i _ _ atB _ _ => exact (disjoint.callerChild i (atB.symm.trans pc)).elim
    | loaderStep r _ _ mem inside _ _ => exact (disjoint.childLoader r mem (pc ▸ inside)).elim
    | child _ _ doneSecond later =>
      obtain ⟨rfl, rfl⟩ := doneFirst.unique doneSecond
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bind _ _ _ atB _ _ => exact (disjoint.childForeign _ (by simp) (pc.symm.trans atB)).elim
    | send _ _ atB _ _ _ _ => exact (disjoint.childForeign _ (by simp) (pc.symm.trans atB)).elim
    | errno _ _ atB _ _ => exact (disjoint.childForeign _ (by simp) (pc.symm.trans atB)).elim
  | bind name _ away atA args _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step i _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atB.symm.trans atA)).elim
    | loaderStep r _ _ mem inside _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atA ▸ inside)).elim
    | child start _ _ _ => exact (disjoint.childForeign _ (by simp) (start.symm.trans atA)).elim
    | bind next _ _ _ nextArgs later =>
      have same := bindingNames (args.1.symm.trans nextArgs.1)
      subst next
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
    | send _ _ atB _ _ _ _ => exact (disjoint.sendBinder (atB.symm.trans atA)).elim
    | errno _ _ atB _ _ => exact (disjoint.errorBinder (atB.symm.trans atA)).elim
  | send _ away atA _ _ _ _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step i _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atB.symm.trans atA)).elim
    | loaderStep r _ _ mem inside _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atA ▸ inside)).elim
    | child start _ _ _ => exact (disjoint.childForeign _ (by simp) (start.symm.trans atA)).elim
    | bind _ _ _ atB _ _ => exact (disjoint.sendBinder (atA.symm.trans atB)).elim
    | send _ _ _ _ _ _ later =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩
  | errno _ away atA _ _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step i _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atB.symm.trans atA)).elim
    | loaderStep r _ _ mem inside _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atA ▸ inside)).elim
    | child start _ _ _ => exact (disjoint.childForeign _ (by simp) (start.symm.trans atA)).elim
    | bind _ _ _ atB _ _ => exact (disjoint.errorBinder (atA.symm.trans atB)).elim
    | errno _ _ _ _ later =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih later endFirst endSecond
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem Replay.remainder {env base stop loader phase initial s t trace other sent effects final past}
    (disjoint : DistinctPC base loader)
    (first : Replay env loader base stop phase initial trace sent final s)
    (second : Replay env loader base stop phase initial other effects past t)
    (endSecond : t.pc = stop) :
    ∃ suffix io, Replay env loader base stop final s suffix io past t ∧
      other = trace ++ suffix ∧ effects = sent ++ io := by
  induction first generalizing t other effects past with
  | done => exact ⟨other, effects, second, rfl, rfl⟩
  | step i _ away atA fetch _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step _ _ _ _ fetched later =>
      cases sameInstruction fetch fetched
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩
    | loaderStep r _ _ member inside _ _ =>
      exact (disjoint.callerLoader i r member (atA ▸ inside)).elim
    | child start _ _ _ => exact (disjoint.callerChild i (atA.symm.trans start)).elim
    | bind _ _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atA.symm.trans atB)).elim
    | send _ _ atB _ _ _ _ => exact (disjoint.callerForeign i _ (by simp) (atA.symm.trans atB)).elim
    | errno _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atA.symm.trans atB)).elim
  | loaderStep r _ away mem inside fetch _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step j _ _ atB _ _ => exact (disjoint.callerLoader j r mem (atB ▸ inside)).elim
    | loaderStep _ _ _ _ _ fetched later =>
      cases sameInstruction fetch fetched
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩
    | child start _ _ _ => exact (disjoint.childLoader r mem (start ▸ inside)).elim
    | bind _ _ _ atB _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atB ▸ inside)).elim
    | send _ _ atB _ _ _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atB ▸ inside)).elim
    | errno _ _ atB _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atB ▸ inside)).elim
  | child pc away doneFirst _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step i _ _ atB _ _ => exact (disjoint.callerChild i (atB.symm.trans pc)).elim
    | loaderStep r _ _ mem inside _ _ => exact (disjoint.childLoader r mem (pc ▸ inside)).elim
    | child _ _ doneSecond later =>
      obtain ⟨rfl, rfl⟩ := doneFirst.unique doneSecond
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, by simp [List.append_assoc], rfl⟩
    | bind _ _ _ atB _ _ => exact (disjoint.childForeign _ (by simp) (pc.symm.trans atB)).elim
    | send _ _ atB _ _ _ _ => exact (disjoint.childForeign _ (by simp) (pc.symm.trans atB)).elim
    | errno _ _ atB _ _ => exact (disjoint.childForeign _ (by simp) (pc.symm.trans atB)).elim
  | bind name _ away atA args _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step i _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atB.symm.trans atA)).elim
    | loaderStep r _ _ mem inside _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atA ▸ inside)).elim
    | child start _ _ _ => exact (disjoint.childForeign _ (by simp) (start.symm.trans atA)).elim
    | bind next _ _ _ nextArgs later =>
      have same := bindingNames (args.1.symm.trans nextArgs.1)
      subst next
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩
    | send _ _ atB _ _ _ _ => exact (disjoint.sendBinder (atB.symm.trans atA)).elim
    | errno _ _ atB _ _ => exact (disjoint.errorBinder (atB.symm.trans atA)).elim
  | send _ away atA _ _ _ _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step i _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atB.symm.trans atA)).elim
    | loaderStep r _ _ mem inside _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atA ▸ inside)).elim
    | child start _ _ _ => exact (disjoint.childForeign _ (by simp) (start.symm.trans atA)).elim
    | bind _ _ _ atB _ _ => exact (disjoint.sendBinder (atA.symm.trans atB)).elim
    | send _ _ _ _ _ _ later =>
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩
  | errno _ away atA _ _ ih =>
    cases second with
    | done => exact (away endSecond).elim
    | step i _ _ atB _ _ => exact (disjoint.callerForeign i _ (by simp) (atB.symm.trans atA)).elim
    | loaderStep r _ _ mem inside _ _ => exact (disjoint.loaderForeign r mem _ (by simp) (atA ▸ inside)).elim
    | child start _ _ _ => exact (disjoint.childForeign _ (by simp) (start.symm.trans atA)).elim
    | bind _ _ _ atB _ _ => exact (disjoint.errorBinder (atA.symm.trans atB)).elim
    | errno _ _ _ _ later =>
      obtain ⟨suffix, io, finish, rfl, rfl⟩ := ih later endSecond
      exact ⟨suffix, io, finish, rfl, rfl⟩

end Discv5.ShellSend.ARM64.MacOS
