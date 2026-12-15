
import Equal.Discv5ShellNowX86_64MacOS
import Equal.Discv5ShellEndpointX86_64MacOS

namespace Discv5.ShellReceive.MacOS.X86_64

open X86

set_option maxRecDepth 4096

theorem endpoint_prefix {base stop : Val} {start mid final : Cpu}
    {before full : List Discv5.Action.X86_64.Access}
    (pre : Discv5.ShellEndpoint.X86_64.Segment .macos base stop start before mid)
    (run : Discv5.ShellEndpoint.X86_64.Completed .macos base stop start full final) :
    ∃ suffix, full = before ++ suffix ∧
      Discv5.ShellEndpoint.X86_64.Completed .macos base stop mid suffix final := by
  induction pre generalizing full final with
  | nil => exact ⟨full, rfl, run⟩
  | next live away fetched tail ih =>
    cases run with
    | returned stopped => exact (away stopped).elim
    | next _ _ another remaining =>
      rw [fetched] at another
      obtain rfl := Option.some.inj another
      obtain ⟨suffix, eq, last⟩ := ih remaining
      exact ⟨suffix, congrArg (_ :: ·) eq, last⟩

theorem endpoint_prefix_bound
    (g : Discv5.Zero.X86_64.Grants) (start mid : Cpu)
    (before : List Discv5.Action.X86_64.Access)
    (entry : Discv5.ShellEndpoint.X86_64.Entry .macos g start)
    (segment : Discv5.ShellEndpoint.X86_64.Segment .macos start.rip
      (Discv5.ShellEndpoint.X86_64.continuation start) start before mid) :
    before.length ≤ 28 := by
  let child := _root_.X86_64.MacOS.discv5_shell_endpoint.equal
  obtain ⟨_, _, run, bound, _⟩ := child.termination g start entry
  obtain ⟨suffix, traceEq, _⟩ := endpoint_prefix segment run
  rw [traceEq, List.length_append] at bound
  omega

open Discv5.ShellNow.X86_64.MacOS in
theorem clock_prefix {api stop : Val} {completion : Completion} {start mid final : Cpu}
    {earlier full : List Observation}
    (pre : Replay api stop completion start earlier mid)
    (run : Replay api stop completion start full final)
    (terminal : final.rip = stop) :
    ∃ later, full = earlier ++ later ∧ Replay api stop completion mid later final := by
  induction pre generalizing full final with
  | done => exact ⟨full, rfl, run⟩
  | instruction i live running outside fetched retired before ih =>
    cases run with
    | done => exact False.elim (running terminal)
    | instruction j _ _ _ nextDecoded nextRetired later =>
      have same := fetch_decode_unique _ _ _ fetched nextDecoded
      subst j
      cases retired.symm.trans nextRetired
      obtain ⟨rest, eq, tail⟩ := ih later terminal
      exact ⟨rest, congrArg (_ :: ·) eq, tail⟩
    | clock _ atAPI => exact False.elim (outside atAPI)
  | clock _ atAPI running _ before ih =>
    cases run with
    | done => exact False.elim (running terminal)
    | instruction _ _ _ outside => exact False.elim (outside atAPI)
    | clock _ _ _ _ later =>
      obtain ⟨rest, eq, tail⟩ := ih later terminal
      exact ⟨rest, congrArg (_ :: ·) eq, tail⟩

theorem clock_prefix_bound (g : Discv5.ShellNow.X86_64.MacOS.Grants)
    (api : Val) (completion : Discv5.ShellNow.X86_64.MacOS.Completion) (start mid : Cpu)
    (before : List Discv5.ShellNow.X86_64.MacOS.Observation)
    (entry : Discv5.ShellNow.X86_64.MacOS.Entry g api start)
    (segment : Discv5.ShellNow.X86_64.MacOS.Replay api
      (Discv5.ShellNow.X86_64.MacOS.continuation start) completion start before mid) :
    before.length ≤ 9 := by
  let child := _root_.X86_64.MacOS.discv5_shell_now.equal
  obtain ⟨_, _, _, _, _, prefixes⟩ := child.termination g api completion start entry
  exact prefixes mid before segment

open Discv5.ShellNow.X86_64.MacOS in
theorem clock_same_length {api stop : Val} {completion : Completion} {start l r : Cpu}
    {left right : List Observation}
    (a : Replay api stop completion start left l)
    (b : Replay api stop completion start right r)
    (same : left.length = right.length) : l = r := by
  induction a generalizing r right with
  | done =>
    cases b <;> simp_all
  | instruction i live running outside fetched retired before ih =>
    cases b with
    | done => simp at same
    | instruction j _ _ _ nextDecoded nextRetired later =>
      have sameInstr := fetch_decode_unique _ _ _ fetched nextDecoded
      subst j
      cases retired.symm.trans nextRetired
      exact ih later (by simpa using same)
    | clock _ atAPI => exact False.elim (outside atAPI)
  | clock _ atAPI _ _ before ih =>
    cases b with
    | done => simp at same
    | instruction _ _ _ outside => exact False.elim (outside atAPI)
    | clock _ _ _ _ later => exact ih later (by simpa using same)

open Discv5.ShellNow.X86_64.MacOS in
theorem clock_at_api {g : Grants} {api : Val} {completion : Completion} {start mid : Cpu}
    {earlier : List Observation}
    (entry : Entry g api start)
    (pre : Replay api (continuation start) completion start earlier mid)
    (atAPI : mid.rip = api) :
    mid = called api start := by
  have known := replay entry completion
  have stopped := (run_finished entry completion).1.2
  obtain ⟨later, same, tail⟩ := clock_prefix pre known stopped
  have callObservation :
      ∃ rest, later = {pc := api, width := 0, read := none, write := none, call := true} :: rest := by
    cases tail with
    | done => exact False.elim (entry.apiOutside.2 (atAPI.symm.trans stopped))
    | instruction _ _ _ outside => exact False.elim (outside atAPI)
    | clock => exact ⟨_, rfl⟩
  obtain ⟨rest, restEq⟩ := callObservation
  have hit : ((runTrace api completion start)[earlier.length]?).any Observation.call = true := by
    rw [same, restEq, List.getElem?_append_right (by omega)]
    simp
  have indexBound : earlier.length < 9 := by
    have length : (runTrace api completion start).length = 9 := rfl
    rw [same, restEq, List.length_append, List.length_cons] at length
    omega
  have onlyCall : ∀ i : Fin 9, ((runTrace api completion start)[i.val]?).any Observation.call = true →
      i.val = 3 := by
    intro i
    have alternatives : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by have := i.isLt; omega
    rcases i with ⟨i, bound⟩
    dsimp only at alternatives ⊢
    rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro h <;> first | exact rfl | cases h
  have lengthEq := onlyCall ⟨earlier.length, indexBound⟩ hit
  let steps := [observe start ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩,
    observe (reserved start) ⟨.mov .d (.reg .rdi) (.imm 4),5⟩,
    observe (arguments start) callInstruction]
  have first : Replay api (continuation start) completion start steps (called api start) := by
    have r0 : start.rip ≠ continuation start := by simpa using main_running entry 0 (by decide)
    have a0 : start.rip ≠ api := by simpa using main_outside entry 0 (by decide)
    have r1 : (reserved start).rip ≠ continuation start := by
      simpa [reserved_pc] using main_running entry 4 (by decide)
    have a1 : (reserved start).rip ≠ api := by simpa [reserved_pc] using main_outside entry 4 (by decide)
    have r2 : (arguments start).rip ≠ continuation start := by
      simpa [arguments_pc] using main_running entry 9 (by decide)
    have a2 : (arguments start).rip ≠ api := by
      simpa [arguments_pc] using main_outside entry 9 (by decide)
    have stable0 : CodeStable start start := by intro a ha; rfl
    have stable1 : CodeStable start (reserved start) := by intro a _; rw [reserved_mem]
    have stable2 : CodeStable start (arguments start) := by intro a _; rw [arguments_mem]
    have f0 := fetch_main entry stable0 0 4 (by decide) (by simp)
    have f1 := fetch_main entry stable1 4 5 (by decide) (reserved_pc start)
    have f2 := fetch_main entry stable2 9 6 (by decide) (arguments_pc start)
    unfold steps
    apply Replay.instruction ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩ entry.live r0 a0
    · rw [f0]; rfl
    · exact reserve_effect start entry.live
    apply Replay.instruction ⟨.mov .d (.reg .rdi) (.imm 4),5⟩
      (by simpa [reserved_live] using entry.live) r1 a1
    · rw [f1]; rfl
    · exact arguments_effect start entry.live
    apply Replay.instruction callInstruction (by simpa [arguments_live] using entry.live) r2 a2
    · change decode (fetch (arguments start) 6) = some callInstruction
      rw [f2]
      rfl
    · exact call_effect entry
    exact .done _
  exact clock_same_length pre first lengthEq

end Discv5.ShellReceive.MacOS.X86_64
