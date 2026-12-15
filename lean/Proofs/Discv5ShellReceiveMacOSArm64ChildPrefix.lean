import Equal.Discv5ShellEndpointARM64MacOS
import Equal.Discv5ShellNowARM64MacOS

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

namespace Endpoint
open Discv5.ShellEndpoint.ARM64

theorem extend {base stop : Address} {start intermediate finish : State}
    {before full : List Discv5.ShellSockaddr.ARM64.Observation}
    (prefixRun : Segment .macos base stop start before intermediate)
    (finished : Completed .macos base stop start full finish) :
    ∃ suffix, full = before ++ suffix ∧ Completed .macos base stop intermediate suffix finish := by
  induction prefixRun generalizing finish full with
  | nil => exact ⟨full, rfl, finished⟩
  | next live inside fetched _ ih =>
    cases finished with
    | returned same => exact False.elim (inside same)
    | next _ _ other remaining =>
      rw [fetched] at other
      cases other
      obtain ⟨suffix, trace, run⟩ := ih remaining
      exact ⟨suffix, congrArg (_ :: ·) trace, run⟩

theorem prefix_scope {start intermediate : State} {before : List Discv5.ShellSockaddr.ARM64.Observation}
    (entry : Entry .macos start)
    (prefixRun : Segment .macos start.pc (continuation start) start before intermediate) :
    before.length ≤ 26 ∧ ∀ observation ∈ before, Granted start observation := by
  have equality := _root_.ARM64.MacOS.discv5_shell_endpoint.equal
  obtain ⟨finish, trace, finished, bounded, _⟩ := equality.termination start entry
  obtain ⟨suffix, rfl, _⟩ := extend prefixRun finished
  have granted := (equality.memorySafety start finish (before ++ suffix) entry finished).1
  exact ⟨by simp only [List.length_append] at bounded; omega,
    fun observation observed => granted observation (List.mem_append_left _ observed)⟩

end Endpoint

namespace Clock
open Discv5.ShellNow.ARM64.System

theorem extend {base api stop : Address} {c : Discv5.ShellNow.ARM64.System.Completion}
    {start intermediate finish : State} {before full : List Observation}
    (prefixRun : Segment .macos base api stop c start before intermediate)
    (finished : Returned .macos base api stop c start full finish) :
    ∃ suffix, full = before ++ suffix ∧ Returned .macos base api stop c intermediate suffix finish := by
  induction prefixRun generalizing finish full with
  | empty => exact ⟨full, rfl, finished⟩
  | instruction live inside ordinary region fetched _ ih =>
    cases finished with
    | done same => exact False.elim (inside same)
    | instruction _ _ _ _ other remaining =>
      rw [fetched] at other
      cases other
      obtain ⟨suffix, trace, run⟩ := ih remaining
      exact ⟨suffix, congrArg (_ :: ·) trace, run⟩
    | boundary _ _ atAPI => exact False.elim (ordinary atAPI)
  | boundary live inside atAPI args link _ ih =>
    cases finished with
    | done same => exact False.elim (inside same)
    | instruction _ _ ordinary => exact False.elim (ordinary atAPI)
    | boundary _ _ _ _ _ remaining =>
      obtain ⟨suffix, trace, run⟩ := ih remaining
      exact ⟨suffix, congrArg (_ :: ·) trace, run⟩

theorem prefix_scope {api : Address} {c : Discv5.ShellNow.ARM64.System.Completion}
    {start intermediate : State} {before : List Observation}
    (entry : Entry .macos api start)
    (prefixRun : Segment .macos start.pc api (continuation start) c start before intermediate) :
    before.length ≤ 19 ∧ ∀ observation ∈ before, Granted .macos api start observation := by
  have equality := _root_.ARM64.MacOS.discv5_shell_now.equal
  obtain ⟨finish, trace, finished, bounded, _⟩ := equality.termination api c start entry
  obtain ⟨suffix, rfl, _⟩ := extend prefixRun finished
  have granted := (equality.memorySafety api c start finish (before ++ suffix) entry finished).1
  exact ⟨by change (before ++ suffix).length ≤ 19 at bounded
            simp only [List.length_append] at bounded
            omega,
    fun observation observed => granted observation (List.mem_append_left _ observed)⟩

end Clock
end Discv5.ShellReceive.MacOS.ARM64
