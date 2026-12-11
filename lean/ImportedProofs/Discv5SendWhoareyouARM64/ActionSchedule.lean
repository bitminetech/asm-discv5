import ImportedProofs.Discv5SendWhoareyouARM64.ZeroReplay

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 8192

private theorem action_loaded_after {base : Address} {s t : State}
    (image : Discv5.Action.ARM64.ImageLoaded base s.mem) (frame : ExecutableStable s t) :
    Discv5.Action.ARM64.ImageLoaded base t.mem := by
  intro i
  obtain ⟨aligned, exec, word⟩ := image i
  have same := frame.word (Discv5.Action.ARM64.sitePC base i) exec
  exact ⟨aligned, same.1, same.2.trans word⟩

theorem schedule_action {s t : State} {actual : Nat} {trace : Discv5.Action.ARM64.Transcript}
    (entry : Discv5.Action.ARM64.Entry actual s) (ran : Discv5.Action.ARM64.Completed s t trace)
    {scope : BorrowScope} {images : Program → Prop} (env : BorrowEnvironment scope (fun _ => True))
    (parent : images (Discv5.Action.ARM64.program s.pc))
    (child : images (Discv5.Zero.ARM64.program (Discv5.Action.ARM64.childBase s.pc)))
    (ownCode : ∀ p, (Discv5.Action.ARM64.callerCode s).Contains p → scope.protected p)
    (zeroCode : ∀ p, (Discv5.Action.ARM64.calleeCode s).Contains p → scope.protected p)
    (scratch : ∀ p, (Discv5.Action.ARM64.scratchLoan s).Contains p → scope.protected p)
    (loan : ∀ p, (Discv5.Action.ARM64.loan s).Contains p → scope.exclusive p)
    (stack : ∀ p, (Discv5.Action.ARM64.frame s).Contains p → scope.exclusive p)
    (tick : Nat) (ambient : State) (cpu : CPUProjection s = CPUProjection ambient)
    (cells : SameCellsOn scope.protected s.mem ambient.mem) :
    ∃ out seen, Interleaved images env tick ambient seen out ∧
      seen.length = trace.length ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn scope.protected t.mem out.mem ∧ NativeFrame s t := by
  have checked := _root_.ARM64.discv5_action.equal
  have granted := (checked.memorySafety actual s t trace entry ran).1
  have returnLive := (checked.abi actual s t trace entry ran).2.1
  have owns (e) (h : Discv5.Action.ARM64.BodyGranted s e) : ActionGranted scope e := by
    refine ⟨fun j jt => ownCode _ (h.2.1 j jt), ?_, ?_⟩
    · intro addr width reads j jt
      rcases h.2.2.1 addr width reads with slot | record | frame
      · exact scratch _ (slot j jt)
      · exact .inr (loan _ (record j jt))
      · exact .inr (stack _ (frame j jt))
    · intro addr width writes j jt
      rcases (h.2.2.2 addr width writes).2 with record | frame
      · exact loan _ (record j jt)
      · exact stack _ (frame j jt)
  cases ran with
  | rejected run link =>
    obtain ⟨out, events, path, n, oc, om, exec⟩ := schedule_action_body run returnLive
      entry.callerImage env (fun e h => owns e (granted e h)) tick ambient cpu cells
    exact ⟨out, events, path.interleaved parent, by simp [Discv5.Action.ARM64.Transcript.length,
      Discv5.Action.ARM64.Transcript.body, Discv5.Action.ARM64.Transcript.child, n], oc, om, exec⟩
  | @appended u v t before after zeros first atZero lr zeroRun last returned =>
    obtain ⟨rfl, fits⟩ := Discv5.Action.ARM64.canonical_child entry first atZero
    let u := Discv5.Action.ARM64.calleeEntry s
    have zentry := Discv5.Action.ARM64.zero_entry entry fits
    have zcode (p) (h : Discv5.Zero.ARM64.Within u.pc 40 p) : scope.protected p := by
      obtain ⟨i, hi, rfl⟩ := h
      apply zeroCode
      exact Discv5.Bucket.ARM64.offset_in entry.childValid hi
    have zdst (p) (h : Discv5.Zero.ARM64.Within (Discv5.Zero.ARM64.destination u)
        (Discv5.Zero.ARM64.size u) p) : scope.exclusive p := by
      obtain ⟨i, hi, rfl⟩ := h
      exact loan _ (Discv5.Action.ARM64.allocated_output entry fits i hi)
    obtain ⟨a, aEvents, aPath, na, aCPU, aCells, aFrame⟩ := schedule_action_body first zentry.cursor.live.running
      entry.callerImage env (fun e h => owns e (granted e (List.mem_append_left _ h))) tick ambient cpu cells
    have intoZero := aPath.interleaved parent
    obtain ⟨b, bEvents, bPath, nb, bCPU, bCells, bCode⟩ :=
      schedule_zero zentry zeroRun env zcode zdst intoZero.finishTick a aCPU aCells
    have bFrame : NativeFrame u v := ⟨bCode, zero_platform zentry zeroRun⟩
    have afterZero := intoZero.append (bPath.interleaved (by change images (Discv5.Zero.ARM64.program u.pc); rw [atZero]; exact child))
    have image := action_loaded_after entry.callerImage (aFrame.trans bFrame).code
    obtain ⟨out, cEvents, cPath, nc, cCPU, cCells, cFrame⟩ := schedule_action_body last returnLive image
      env (fun e h => owns e (granted e (List.mem_append_right _ h))) afterZero.finishTick b bCPU bCells
    refine ⟨out, _, afterZero.append (cPath.interleaved parent), ?_, cCPU, cCells, aFrame.trans (bFrame.trans cFrame)⟩
    simp only [List.length_append, Discv5.Action.ARM64.Transcript.length, Discv5.Action.ARM64.Transcript.body,
      Discv5.Action.ARM64.Transcript.child, na, nb, nc]
    omega

end Discv5.SendWhoareyou.ARM64
