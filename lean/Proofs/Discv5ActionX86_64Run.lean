import Proofs.Discv5ActionX86_64Emit
import Requirements.Discv5ActionX86_64

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in)

set_option maxRecDepth 9500
set_option maxHeartbeats 1600000

theorem fetched_inside {g : Grants} {extent : Nat} {s u : Cpu} (entry : Entry g extent s)
    {ins : Instr} (found : fetch s.rip u = some ins) : (callerCode s).Contains u.rip := by
  let off := (u.rip - s.rip).toNat
  have h : off ∈ offsets := by
    unfold fetch at found
    by_cases inRange : off ∈ offsets
    · exact inRange
    · change (if off ∈ offsets then _ else _) = _ at found
      simp only [if_neg inRange, reduceCtorEq] at found
  have small : ∀ x ∈ offsets, x < 100 := by decide +kernel
  have range := offset_in entry.callerValid (small off h)
  have pc : s.rip + BitVec.ofNat 64 off = u.rip := by
    change s.rip + BitVec.ofNat 64 (u.rip - s.rip).toNat = u.rip
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact pc ▸ range

theorem Replay.unique {g : Grants} {extent : Nat} {s u t v : Cpu} {a b : List Access} (entry : Entry g extent s)
    (first : Replay s.rip (continuation s) u a t) (second : Replay s.rip (continuation s) u b v)
    (left : ¬ (callerCode s).Contains t.rip) (right : ¬ (callerCode s).Contains v.rip) :
    t = v ∧ a = b := by
  induction first generalizing b v with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ fetch _ => exact (left (fetched_inside entry fetch)).elim
  | next _ _ fetch _ ih =>
    cases second with
    | done => exact (right (fetched_inside entry fetch)).elim
    | next _ _ also rest =>
      have same := Option.some.inj (fetch.symm.trans also)
      subst_vars
      obtain ⟨cpu, trace⟩ := ih rest left right
      exact ⟨cpu, congrArg (_ :: ·) trace⟩

theorem child_outside {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    ¬ (callerCode s).Contains (target s.rip) := by
  have child : (childCode s).Contains (target s.rip) := by
    simpa using offset_in entry.childValid (i := 0) (by change 0 < 11; decide)
  exact fun caller => entry.codeApart _ caller child

theorem child_distinct {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    target s.rip ≠ continuation s := by
  intro eq
  apply entry.returnApart.2.1
  have child : (childCode s).Contains (target s.rip) := by
    simpa using offset_in entry.childValid (i := 0) (by change 0 < 11; decide)
  exact eq ▸ child

def initialTrace (s : Cpu) : List Access :=
  (spillTrace s 6 ++ [⟨s.rip + 10, 4, none, none⟩]) ++ headerTrace s ++ capacityTrace s

theorem first_part {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) s (initialTrace s) (firstBranch s) :=
  ((prologue entry).append (read_header entry)).append (compare_capacity entry)

theorem canonical_call {g : Grants} {extent : Nat} {s u : Cpu} {events : List Access} (entry : Entry g extent s)
    (run : Replay s.rip (continuation s) s events u) (there : u.rip = target s.rip) :
    u = entered s ∧ size s ≤ available s := by
  have outside : ¬ (callerCode s).Contains u.rip := there.symm ▸ child_outside entry
  by_cases space : size s ≤ available s
  · have canonical := (first_part entry).append (reserve entry space)
    exact ⟨(Replay.unique entry run canonical outside (child_outside entry)).1, space⟩
  · have ready := reject_ready entry (Nat.lt_of_not_ge space)
    have canonical := (first_part entry).append (return_path entry ready)
    have same := (Replay.unique entry run canonical outside entry.returnApart.1).1
    exact (child_distinct entry (there.symm.trans (congrArg Cpu.rip same))).elim

theorem Completed.unique {g : Grants} {extent : Nat} {s t v : Cpu} {a b : Transcript} (entry : Entry g extent s)
    (left : Completed s t a) (right : Completed s v b) : t = v ∧ a = b := by
  have outside {u : Cpu} (done : u.rip = continuation s) : ¬ (callerCode s).Contains u.rip :=
    done.symm ▸ entry.returnApart.1
  have childOut {u : Cpu} (there : u.rip = target s.rip) : ¬ (callerCode s).Contains u.rip :=
    there.symm ▸ child_outside entry
  cases left with
  | rejected ranL finalL =>
    cases right with
    | rejected ranR finalR =>
      obtain ⟨states, traces⟩ := Replay.unique entry ranL ranR (outside finalL) (outside finalR)
      exact ⟨states, congrArg Transcript.rejected traces⟩
    | appended runR thereR _ _ _ _ =>
      have same := (Replay.unique entry ranL runR (outside finalL) (childOut thereR)).1
      exact (child_distinct entry (thereR.symm.trans ((congrArg Cpu.rip same).symm.trans finalL))).elim
  | appended runL thereL linkL zeroL backL finalL =>
    cases right with
    | rejected ranR finalR =>
      have same := (Replay.unique entry runL ranR (childOut thereL) (outside finalR)).1
      exact (child_distinct entry (thereL.symm.trans ((congrArg Cpu.rip same).trans finalR))).elim
    | appended runR thereR linkR zeroR backR finalR =>
      obtain ⟨rfl, before⟩ := Replay.unique entry runL runR (childOut thereL) (childOut thereR)
      obtain ⟨same, zero⟩ := Discv5.Zero.X86_64.Retires.unique zeroL.1 zeroR.1 zeroL.2 zeroR.2
      subst_vars
      obtain ⟨finish, after⟩ := Replay.unique entry backL backR (outside finalL) (outside finalR)
      exact ⟨finish, by rw [after]⟩

def canonicalTrace (s : Cpu) : Transcript :=
  if size s ≤ available s then .appended (initialTrace s ++ reserveTrace s) (zeroTrace s) (emitTrace s ++ returnTrace s)
  else .rejected (initialTrace s ++ returnTrace s)

def epilogueStart (s : Cpu) : Cpu := if size s ≤ available s then emitted s else firstBranch s

theorem canonical_run {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) :
    Completed s (returned s (epilogueStart s)) (canonicalTrace s) ∧ ReturnReady s (epilogueStart s) := by
  by_cases space : size s ≤ available s
  · have ready := emit_ready callee entry space
    rw [epilogueStart, if_pos space, canonicalTrace, if_pos space]
    exact ⟨.appended ((first_part entry).append (reserve entry space)) rfl (child_link s)
      (zero_run entry space) ((emit callee entry space).append (return_path entry ready)) rfl, ready⟩
  · have ready := reject_ready entry (Nat.lt_of_not_ge space)
    rw [epilogueStart, if_neg space, canonicalTrace, if_neg space]
    exact ⟨.rejected ((first_part entry).append (return_path entry ready)) rfl, ready⟩

end Discv5.Action.X86_64
