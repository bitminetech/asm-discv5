import Proofs.Discv5SetEndpointX86_64EntryShape

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

inductive WrapperShape (initial current : Cpu) : Prop where
  | caller (i : Site) (pc : current.rip = sitePC initial.rip i)
      (sp : current.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth i)) : WrapperShape initial current
  | entry (pc : current.rip = entrySetTarget initial.rip)
      (sp : current.regs.rsp = initial.regs.rsp - 80#64) : WrapperShape initial current
  | store (pc : current.rip = storeBETarget initial.rip)
      (sp : current.regs.rsp = initial.regs.rsp - 80#64) : WrapperShape initial current
  | returned (pc : current.rip = continuation initial)
      (sp : current.regs.rsp = initial.regs.rsp + 8#64) : WrapperShape initial current

theorem wrapper_replay_start_live {g : Grants} {base stop : Val} {s t : Cpu}
    {events : List Event} (run : Replay g base stop s events t) (finalLive : t.ms = none) : s.ms = none := by
  cases run with
  | done => exact finalLive
  | next _ live => exact live
  | entrySet _ _ _ _ ready => exact ready.live
  | storeBE _ _ ready => exact ready.running

theorem wrapper_targets_distinct (base : Val) : entrySetTarget base ≠ storeBETarget base := by
  intro same
  change base - 640#64 = base - 5696#64 at same
  have difference := congrArg (fun a : Val => a - base) same
  have left : (base - 640#64) - base = -640#64 := by
    rw [show base - 640#64 = base + (-640#64) from BitVec.sub_eq_add_neg _ _, BitVec.add_comm, BitVec.add_sub_cancel]
  have right : (base - 5696#64) - base = -5696#64 := by
    rw [show base - 5696#64 = base + (-5696#64) from BitVec.sub_eq_add_neg _ _, BitVec.add_comm, BitVec.add_sub_cancel]
  change (base - 640#64) - base = (base - 5696#64) - base at difference
  rw [left,right] at difference
  contradiction

theorem wrapper_entry_away_from_return {g : Grants} {s : Cpu} (entry : Entry g s) :
    entrySetTarget s.rip ≠ continuation s := by
  intro same
  apply entry.returnOutside (entryCode s) (by simp [codeRegions])
  rw [← same]
  have inside := Discv5.Bucket.X86_64.offset_in
    (entry.textValid (entryCode s) (by simp [codeRegions])) (i:=0) (by change 0 < Discv5.EntrySet.Image.x86_64.length; decide)
  simpa [entryCode] using inside

theorem wrapper_store_away_from_return {g : Grants} {s : Cpu} (entry : Entry g s) :
    storeBETarget s.rip ≠ continuation s := by
  intro same
  apply entry.returnOutside (storeCode s) (by simp [codeRegions])
  rw [← same]
  have inside := Discv5.Bucket.X86_64.offset_in
    (entry.textValid (storeCode s) (by simp [codeRegions])) (i:=0) (by change 0 < Discv5.StoreBE.X86_64.imageBytes.length; decide)
  simpa [storeCode] using inside

theorem wrapper_shape_run {g : Grants} {initial final current finish : Cpu}
    {full before events after : List Event}
    (entry : Entry g initial) (done : Completed g initial final full)
    (run : Replay g initial.rip (continuation initial) current events finish)
    (pre : Replay g initial.rip (continuation initial) initial before current)
    (splitTrace : full = before ++ events ++ after) (finalLive : finish.ms = none)
    (clear : current.flags.df = false) (shape : WrapperShape initial current) : WrapperShape initial finish := by
  induction run generalizing before with
  | done => exact shape
  | @next state finish tail i live running pc fetched rest ih =>
    have nextLive := wrapper_replay_start_live rest finalLive
    have start : state.rip = sitePC initial.rip i ∧
        state.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth i) := by
      cases shape with
      | caller j pc' sp =>
        have same : i = j := wrapper_site_injective (pc.symm.trans pc')
        subst j
        exact ⟨pc,sp⟩
      | entry pc' sp => exact (wrapper_site_ne_entry initial.rip i (pc.symm.trans pc')).elim
      | store pc' sp => exact (wrapper_site_ne_store initial.rip i (pc.symm.trans pc')).elim
      | returned pc' sp => exact (running pc').elim
    have one : Replay g initial.rip (continuation initial) state
        [.caller (observe state (instructionAt i))] (step (instructionAt i) state) := by
      simpa using Replay.next i live running pc fetched (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ [.caller (observe state (instructionAt i))]) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    have nextClear := ((Discv5.EntrySet.X86_64.endpoint_step_ambient state _ (wrapper_ordinary i)).2.2.1).trans clear
    have nextShape : WrapperShape initial (step (instructionAt i) state) := by
      by_cases call : EntryCall i
      · have call' : i = 18 ∨ i = 30 ∨ i = 43 ∨ i = 49 := by rcases call with h | h | h <;> simp [h]
        exact .entry (wrapper_call_pc live nextLive call start.1) (wrapper_call_depth live nextLive call' start.2)
      · by_cases store : i.val = 43
        · have same : i = 43 := Fin.ext store
          subst i
          exact .store (wrapper_store_pc live nextLive start.1) (wrapper_call_depth live nextLive (by simp) start.2)
        · by_cases ret : i.val = 59
          · have same : i = 59 := Fin.ext ret
            subst i
            have sp : state.regs.rsp = initial.regs.rsp := by
              have h := start.2
              change state.regs.rsp = initial.regs.rsp - 0#64 at h
              simpa using h
            have word := wrapper_prefix_return_word entry done pre (by simpa [List.append_assoc] using splitTrace)
            have effect := wrapper_ret_effect entry live sp word
            exact .returned effect.1 effect.2
          · have a : i.val ≠ 18 := by intro h; apply call; left; exact Fin.ext h
            have b : i.val ≠ 30 := by intro h; apply call; right; left; exact Fin.ext h
            have d : i.val ≠ 49 := by intro h; apply call; right; right; exact Fin.ext h
            obtain ⟨j,nextPC⟩ := wrapper_ordinary_next_site live nextLive start.1 a b store d ret
            exact .caller j nextPC (wrapper_transition live nextLive start.1 start.2 nextPC a b store d ret)
    exact ih pre' split' finalLive nextClear nextShape
  | @entrySet state mid finish tail child i site pc link ready native rest ih =>
    have childSP : state.regs.rsp = initial.regs.rsp - 80#64 := by
      cases shape with
      | caller j pc' sp => exact (wrapper_site_ne_entry initial.rip j (pc'.symm.trans pc)).elim
      | entry _ sp => exact sp
      | store pc' sp => exact (wrapper_targets_distinct initial.rip (pc.symm.trans pc')).elim
      | returned pc' sp => exact (wrapper_entry_away_from_return entry (pc.symm.trans pc')).elim
    obtain ⟨j,nextPC,nextSP⟩ := entry_child_resume site link ready native childSP
    have one : Replay g initial.rip (continuation initial) state (child.map Event.entrySet) mid := by
      simpa using Replay.entrySet i site pc link ready native (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ child.map Event.entrySet) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    exact ih pre' split' finalLive (Discv5.EntrySet.X86_64.endpoint_replay_clear native.1 clear) (.caller j nextPC nextSP)
  | @storeBE state mid finish tail child pc link ready native rest ih =>
    have childSP : state.regs.rsp = initial.regs.rsp - 80#64 := by
      cases shape with
      | caller j pc' sp => exact (wrapper_site_ne_store initial.rip j (pc'.symm.trans pc)).elim
      | entry pc' sp => exact (wrapper_targets_distinct initial.rip (pc'.symm.trans pc)).elim
      | store _ sp => exact sp
      | returned pc' sp => exact (wrapper_store_away_from_return entry (pc.symm.trans pc')).elim
    have resume := store_child_resume link ready native childSP
    have one : Replay g initial.rip (continuation initial) state (child.map Event.storeBE) mid := by
      simpa using Replay.storeBE pc link ready native (.done _)
    have pre' := pre.append one
    have split' : full = (before ++ child.map Event.storeBE) ++ tail ++ after := by
      simpa [List.append_assoc] using splitTrace
    have preserved := (_root_.X86_64.discv5_store_be.equal.abi _ state mid child ready native).2.1
    have nextClear := (congrArg (fun x => x.2.2.2.2.2.1) preserved).trans clear
    exact ih pre' split' finalLive nextClear (.caller 44 resume.1 resume.2)

theorem wrapper_prefix_shape {g : Grants} {initial final mid : Cpu}
    {full before after : List Event} (entry : Entry g initial) (done : Completed g initial final full)
    (pre : Replay g initial.rip (continuation initial) initial before mid)
    (splitTrace : full = before ++ after) (live : mid.ms = none) : WrapperShape initial mid := by
  have start : WrapperShape initial initial := .caller 0
    (by change initial.rip = initial.rip + 0#64; simp)
    (by change initial.regs.rsp = initial.regs.rsp - 0#64; simp)
  exact wrapper_shape_run entry done pre (.done initial) (by simpa using splitTrace) live entry.directionClear start

end Discv5.SetEndpoint.X86_64
