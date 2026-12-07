import Proofs.Discv5MsgFinishARM64Grants
import Requirements.Discv5MsgFinishARM64

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace saveTrace saved_length)
open Discv5.Copy.ARM64 (read_written writeBytes_perm)

theorem Replay.first_unique {base stop : Address} {s a b : State} {x y : List Access}
    (left : Replay base stop s x a) (right : Replay base stop s y b)
    (ra : a.pc = stop) (rb : b.pc = stop) : a = b ∧ x = y := by
  induction left generalizing b y with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ outside _ _ => exact False.elim (outside ra)
  | next _ outside fetch _ ih =>
    cases right with
    | done => exact False.elim (outside rb)
    | next _ _ other _ =>
      cases Option.some.inj (fetch.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih ‹Replay _ _ _ _ _› ra rb
      exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem first_native_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b)
    (ar : a.pc = stop) (br : b.pc = stop) : a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      have agree {x y z : State} (lhs : Step (program base) x y) (rhs : Step (program base) x z) :
          y = z := by
        have noHooks (addr : Address) : (program base).externAt? addr = none := rfl
        cases lhs <;> cases rhs <;> simp_all [noHooks]
      cases agree first second
      exact ih rest ar br

def fullTrace (s : State) : List Access :=
  prepareTrace s ++ (plain s.pc 23 :: headerTrace s) ++
    [plain s.pc 24, plain s.pc 25, plain s.pc 26] ++
    (plain s.pc 27 :: copyTrace s) ++ countTrace s ++ finishTrace s

structure Execution (s t : State) : Prop where
  completed : Completed s t (fullTrace s)
  restored : Restored s t
  memoryFrame : MemFrame s t.mem
  allowed : ∀ e ∈ fullTrace s, Granted s e

theorem execute (header : CheckedHeader) (copy : CheckedCopy) {s : State} (entry : Entry s) :
    ∃ t, Execution s t := by
  obtain ⟨a, before, ready⟩ := prepare entry
  obtain ⟨b, written, after, headerGrant⟩ := call_header header entry ready
  obtain ⟨c, setArgs, args⟩ := prepare_copy entry after
  obtain ⟨d, copied, copyComplete, copyGrant⟩ := call_copy copy entry args
  obtain ⟨e, count, counted⟩ := set_count entry copyComplete
  have frame : MemFrame s (outputMemory s) := counted.memory ▸ counted.cursor.mem
  have restore : AfterCursor s 31 e := ⟨counted.cursor.pc, counted.cursor.live, counted.memory, frame,
    counted.cursor.sp, counted.cursor.frame⟩
  obtain ⟨t, tail, restored, _⟩ := finish entry restore
  refine ⟨t, ⟨(((((before.append written).append setArgs).append copied).append count).append tail),
    restored.returnPC, restored.live⟩, restored, restored.memory.symm ▸ frame, ?_⟩
  intro ev listed
  simp only [fullTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with (((((beginOps | headCall | inHeader) | copyArgs) | copyCall | inCopy) | inCount) | endOps)
  · exact prepare_granted entry ev beginOps
  · subst ev
    exact plain_granted entry 23
  · exact headerGrant ev inHeader
  · rcases copyArgs with rfl | rfl | rfl
    · exact plain_granted entry 24
    · exact plain_granted entry 25
    · exact plain_granted entry 26
  · subst ev
    exact plain_granted entry 27
  · exact copyGrant ev inCopy
  · exact count_granted entry ev inCount
  · exact finish_granted entry ev endOps

theorem execution_of_completed (header : CheckedHeader) (copy : CheckedCopy)
    {s t : State} {trace : List Access} (entry : Entry s) (completed : Completed s t trace) :
    Execution s t ∧ trace = fullTrace s := by
  obtain ⟨other, native⟩ := execute header copy entry
  obtain ⟨rfl, eq⟩ := Replay.first_unique completed.1 native.completed.1 completed.2.1 native.completed.2.1
  exact ⟨native, eq⟩

end Discv5.MsgFinish.ARM64
