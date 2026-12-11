import ImportedProofs.Discv5HashX86_64.Determinism
import ImportedProofs.Discv5HashX86_64.Bounds

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

def finalEvents (base : Val) (s : Cpu) : List Event :=
  suffixEvents base (localBase s) (s.regs.get .rsp) (s.regs.get .rcx)

def allEvents (base sha keccak : Val) (s : Cpu) (n : Nat) (child : List Event) : List Event :=
  prefixEvents base sha keccak s n ++ child ++ finalEvents base s

structure Runs (base sha keccak : Val) (shaWord keccakWord : UInt32) (s out : Cpu) (n : Nat)
    (env : Environment (scope s n base sha keccak)) (tick : Nat) (child : List Event) : Prop where
  witness : ∃ prepared entered childOut,
    Prepared base shaWord keccakWord s prepared n ∧
    PublicDigestTrace base sha keccak prepared (messageAt s n) child ∧
    LocalSchedule base env tick s (prefixEvents base sha keccak s n) entered ∧
    DigestExecution base sha keccak prepared (messageAt s n) env
      (tick + (prefixEvents base sha keccak s n).length) entered.mem childOut child ∧
    LocalSchedule base env (tick + (prefixEvents base sha keccak s n).length + child.length)
      childOut (finalEvents base s) out

def Completed (base sha keccak : Val) (shaWord keccakWord : UInt32) (s out : Cpu)
    (n : Nat) (child : List Event) : Prop :=
  Runs base sha keccak shaWord keccakWord s out n (noPeer (scope s n base sha keccak)) 0 child

theorem canonical_execution {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s : Cpu} {n : Nat} {authority : Authority}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (env : Environment (scope s n base sha keccak)) (tick : Nat) :
    ∃ out child, Runs base sha keccak shaWord keccakWord s out n env tick child ∧
      ScheduledResult s out n ∧ (∀ e ∈ allEvents base sha keccak s n child,
        AllowedEvent (scope s n base sha keccak) e) := by
  obtain ⟨prep, entered, childOut, out, child, ready, trace, first, middle, last, grants, result⟩ :=
    scheduled_wrapper entry env tick
  exact ⟨out, child, ⟨prep, entered, childOut, ready, trace, first, middle, last⟩, result, grants⟩

theorem Runs.sameTrace {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s t left right : Cpu} {n : Nat} {x y : List Event}
    {lenv : Environment (scope s n base sha keccak)} {renv : Environment (scope t n base sha keccak)}
    {leftTick rightTick : Nat}
    (a : Runs base sha keccak shaWord keccakWord s left n lenv leftTick x)
    (b : Runs base sha keccak shaWord keccakWord t right n renv rightTick y)
    (publicInputs : SamePublic s t) :
    x = y ∧ allEvents base sha keccak s n x = allEvents base sha keccak t n y := by
  obtain ⟨_,_,_,leftReady,leftTrace,_⟩ := a.witness
  obtain ⟨_,_,_,rightReady,rightTrace,_⟩ := b.witness
  have child := same_child_trace publicInputs leftReady rightReady leftTrace rightTrace
  refine ⟨child, ?_⟩
  have frame : localBase s = localBase t := by simp only [localBase, publicInputs.stack]
  simp only [allEvents, prefixEvents, finalEvents, frame, publicInputs.source,
    publicInputs.stack, publicInputs.selector, child]

theorem Runs.unique {base sha keccak : Val} {shaWord keccakWord : UInt32} {s left right : Cpu} {n : Nat}
    {env : Environment (scope s n base sha keccak)} {tick : Nat} {x y : List Event}
    (a : Runs base sha keccak shaWord keccakWord s left n env tick x)
    (b : Runs base sha keccak shaWord keccakWord s right n env tick y) :
    left = right ∧ x = y := by
  have events := (a.sameTrace b ⟨rfl,rfl,rfl,rfl,rfl⟩).1
  subst y
  obtain ⟨lp,le,lm,lReady,_,lf,lr,ll⟩ := a.witness
  obtain ⟨rp,re,rm,rReady,_,rf,rr,rl⟩ := b.witness
  have prep := lReady.unique rReady
  have entered := lf.unique rf
  subst rp
  subst re
  have middle := lr.unique rr
  subst rm
  exact ⟨ll.unique rl, rfl⟩

theorem Runs.result {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s out : Cpu} {n : Nat} {authority : Authority}
    {env : Environment (scope s n base sha keccak)} {tick : Nat} {events : List Event}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (run : Runs base sha keccak shaWord keccakWord s out n env tick events) :
    ScheduledResult s out n ∧ (∀ e ∈ allEvents base sha keccak s n events,
      AllowedEvent (scope s n base sha keccak) e) := by
  obtain ⟨canonical, child, schedule, result, grants⟩ := canonical_execution entry env tick
  obtain ⟨sameOut, sameEvents⟩ := run.unique schedule
  subst canonical
  subst child
  exact ⟨result, grants⟩

theorem Completed.frame {base sha keccak : Val} {shaWord keccakWord : UInt32} {s out : Cpu}
    {n : Nat} {child : List Event} {authority : Authority}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (run : Completed base sha keccak shaWord keccakWord s out n child) :
    ∀ p, ¬(writableStack s).Contains p → ¬(digestOutput s).Contains p → out.mem.read p = s.mem.read p := by
  have grants := (run.result entry).2
  obtain ⟨_,_,_,ready,_,first,middle,last⟩ := run.witness
  intro p offStack offDigest
  have outside : ¬(scope s n base sha keccak).exclusive p := fun hit => hit.elim offStack offDigest
  have a := first.noPeerFrame
    (fun e member => grants _ (List.mem_append_left _ (List.mem_append_left _ member))) p outside
  have b := middle.noPeerFrame ready.forward
    (fun e member => grants _ (List.mem_append_left _ (List.mem_append_right _ member))) p outside
  have c := last.noPeerFrame
    (fun e member => grants _ (List.mem_append_right _ member)) p outside
  exact c.trans (b.trans a)

theorem Runs.bound {base sha keccak : Val} {shaWord keccakWord : UInt32} {s out : Cpu}
    {n : Nat} {child : List Event} {env : Environment (scope s n base sha keccak)} {tick : Nat}
    (run : Runs base sha keccak shaWord keccakWord s out n env tick child)
    (count : n ≤ 304) :
    (allEvents base sha keccak s n child).length ≤ (if s.regs.get .rcx = 0#64 then 25334 else 60333) := by
  obtain ⟨_,_,_,ready,trace,_⟩ := run.witness
  have child := digest_bound trace count
  rw [ready.choice] at child
  simp only [allEvents, List.length_append]
  have first : (prefixEvents base sha keccak s n).length = n + 21 := wrapper_local_bound base sha keccak s n
  rw [first]
  by_cases selected : s.regs.get .rcx = 0#64
  · rw [if_pos selected] at child ⊢
    have final : (finalEvents base s).length = 9 := by
      simp [finalEvents, suffixEvents, restoreEvents, selected]
    omega
  · rw [if_neg selected] at child ⊢
    have final : (finalEvents base s).length = 8 := by
      simp [finalEvents, suffixEvents, restoreEvents, selected]
    omega

end Discv5.Hash.X86_64
