import Proofs.Discv5SetEndpointX86_64WriteFrame

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

inductive EntryShape (initial current : Cpu) : Prop where
  | caller (i : EntrySite) (pc : current.rip = entrySitePC initial.rip i)
      (sp : current.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth i)) : EntryShape initial current
  | copy (pc : current.rip = Discv5.EntrySet.X86_64.copyTarget initial.rip)
      (sp : current.regs.rsp = initial.regs.rsp - 80#64) : EntryShape initial current
  | returned (pc : current.rip = Discv5.EntrySet.X86_64.continuation initial)
      (sp : current.regs.rsp = initial.regs.rsp + 8#64) : EntryShape initial current

theorem entry_copy_away_from_return {g : Discv5.EntrySet.X86_64.Grants} {s : Cpu}
    (entry : Discv5.EntrySet.X86_64.Entry g s) :
    Discv5.EntrySet.X86_64.copyTarget s.rip ≠ Discv5.EntrySet.X86_64.continuation s := by
  intro same
  apply entry.returnOutside (Discv5.EntrySet.X86_64.copyCode s) (by simp [Discv5.EntrySet.X86_64.codeRegions])
  rw [← same]
  have inside := Discv5.Bucket.X86_64.offset_in
    (entry.textValid (Discv5.EntrySet.X86_64.copyCode s) (by simp [Discv5.EntrySet.X86_64.codeRegions]))
    (i:=0) (by change 0 < 9; decide)
  simpa [Discv5.EntrySet.X86_64.copyCode] using inside

theorem entry_shape_run {g : Discv5.EntrySet.X86_64.Grants} {initial final current finish : Cpu}
    {full before events after : List Discv5.EntrySet.X86_64.Event}
    (entry : Discv5.EntrySet.X86_64.Entry g initial)
    (done : Discv5.EntrySet.X86_64.Completed initial final full)
    (run : Discv5.EntrySet.X86_64.Replay initial.rip (Discv5.EntrySet.X86_64.continuation initial) current events finish)
    (pre : Discv5.EntrySet.X86_64.Replay initial.rip (Discv5.EntrySet.X86_64.continuation initial) initial before current)
    (splitTrace : full = before ++ events ++ after) (finalLive : finish.ms = none)
    (clear : current.flags.df = false) (shape : EntryShape initial current) : EntryShape initial finish := by
  induction run generalizing before with
  | done => exact shape
  | @next state finish tail i live running pc fetched rest ih =>
    have nextLive := entry_replay_start_live rest finalLive
    have start : state.rip = entrySitePC initial.rip i ∧
        state.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth i) := by
      cases shape with
      | caller j pc' sp =>
        have same : i = j := entry_site_injective (pc.symm.trans pc')
        subst j
        exact ⟨pc,sp⟩
      | copy pc' sp => exact (entry_site_ne_copy initial.rip i (pc.symm.trans pc')).elim
      | returned pc' sp => exact (running pc').elim
    have one : Discv5.EntrySet.X86_64.Replay initial.rip (Discv5.EntrySet.X86_64.continuation initial) state
        [.caller (Discv5.EntrySet.X86_64.observe state (Discv5.EntrySet.X86_64.instructionAt i))]
        (step (Discv5.EntrySet.X86_64.instructionAt i) state) := by
      simpa using Discv5.EntrySet.X86_64.Replay.next i live running pc fetched (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ [.caller (Discv5.EntrySet.X86_64.observe state (Discv5.EntrySet.X86_64.instructionAt i))]) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    have nextClear := ((Discv5.EntrySet.X86_64.endpoint_step_ambient state _ (Discv5.EntrySet.X86_64.own_ordinary i)).2.2.1).trans clear
    have nextShape : EntryShape initial (step (Discv5.EntrySet.X86_64.instructionAt i) state) := by
      by_cases call : Discv5.EntrySet.X86_64.CopySite i
      · exact .copy (entry_call_pc live nextLive call start.1) (entry_call_depth live nextLive call start.2)
      · by_cases ret : i.val = 80
        · have same : i = 80 := Fin.ext ret
          subst i
          have sp : state.regs.rsp = initial.regs.rsp := by
            have h := start.2
            change state.regs.rsp = initial.regs.rsp - 0#64 at h
            simpa using h
          have word := entry_prefix_return_word entry done pre (by simpa [List.append_assoc] using splitTrace)
          have effect := entry_ret_effect entry live sp word
          exact .returned effect.1 effect.2
        · have a : i.val ≠ 50 := by intro h; apply call; left; exact Fin.ext h
          have b : i.val ≠ 64 := by intro h; apply call; right; left; exact Fin.ext h
          have c : i.val ≠ 69 := by intro h; apply call; right; right; exact Fin.ext h
          obtain ⟨j,nextPC⟩ := entry_ordinary_next_site live nextLive start.1 a b c ret
          exact .caller j nextPC (entry_transition live nextLive start.1 start.2 nextPC a b c ret)
    exact ih pre' split' finalLive nextClear nextShape
  | @copy state mid finish tail copied i site pc link native rest ih =>
    have childSP : state.regs.rsp = initial.regs.rsp - 80#64 := by
      cases shape with
      | caller j pc' sp => exact (entry_site_ne_copy initial.rip j (pc'.symm.trans pc)).elim
      | copy _ sp => exact sp
      | returned pc' sp => exact (entry_copy_away_from_return entry (pc.symm.trans pc')).elim
    have midLive := entry_replay_start_live rest finalLive
    have resume := linked_copy_resume entry done (by simpa [List.append_assoc] using splitTrace) site pc link native clear midLive childSP
    obtain ⟨j,nextPC,nextSP⟩ := resume
    have one : Discv5.EntrySet.X86_64.Replay initial.rip (Discv5.EntrySet.X86_64.continuation initial) state
        (copied.map Discv5.EntrySet.X86_64.Event.copy) mid := by
      simpa using Discv5.EntrySet.X86_64.Replay.copy i site pc link native (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ copied.map Discv5.EntrySet.X86_64.Event.copy) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    exact ih pre' split' finalLive (native.1.forward clear) (.caller j nextPC nextSP)

theorem entry_prefix_shape {g : Discv5.EntrySet.X86_64.Grants} {initial final mid : Cpu}
    {full before after : List Discv5.EntrySet.X86_64.Event}
    (entry : Discv5.EntrySet.X86_64.Entry g initial)
    (done : Discv5.EntrySet.X86_64.Completed initial final full)
    (pre : Discv5.EntrySet.X86_64.Replay initial.rip (Discv5.EntrySet.X86_64.continuation initial) initial before mid)
    (splitTrace : full = before ++ after) (live : mid.ms = none) : EntryShape initial mid := by
  have start : EntryShape initial initial := .caller 0
    (by change initial.rip = initial.rip + 0#64; simp)
    (by change initial.regs.rsp = initial.regs.rsp - 0#64; simp)
  exact entry_shape_run entry done pre (.done initial) (by simpa using splitTrace) live entry.directionClear start

end Discv5.SetEndpoint.X86_64
