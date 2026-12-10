import Proofs.Discv5SessionPutX86_64TailWindow
import Proofs.Discv5SessionPutX86_64ExitStack
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem entry_prefix_images_df {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s u : Cpu} {events : List Access}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s)
    (run : Replay s.rip stop s events u) : Images s.rip u ∧ u.flags.df = false := by
  obtain ⟨t, all, complete, pc, effect, frame, abi, size, access, progress, peer⟩ := expected_entry_complete entry
  have details := progress u events run
  have safe : ∀ e ∈ events, CodeWriteSafe s.rip e := by
    intro e member
    exact bounded_write_safe s e entry.separate ((details.2.2.1 e member).2.2)
  refine ⟨run.images_after entry.images entry.clear safe, ?_⟩
  have eq := congrArg (fun x => x.2.2.2.2.2.1) details.2.1
  exact eq.trans entry.clear

theorem stack_slots (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat) :
    spillAddress s 7 - 8#64 = spillAddress s 8 ∧
    spillAddress s 8 + 8#64 = spillAddress s 7 ∧
    spillAddress s 7 ≠ spillAddress s 8 ∧
    (spillAddress s 7).toNat = s.regs.rsp.toNat - 56 ∧
    (spillAddress s 8).toNat = s.regs.rsp.toNat - 64 := by
  have h7 := spill_nat s (by omega : 64 ≤ s.regs.rsp.toNat) (n := 7) (by omega)
  have h8 := spill_nat s (by omega : 64 ≤ s.regs.rsp.toNat) (n := 8) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [spillAddress, BitVec.sub_sub]
  · rw [← show spillAddress s 7 - 8#64 = spillAddress s 8 by simp [spillAddress, BitVec.sub_sub], BitVec.sub_add_cancel]
  · intro eq; have h := congrArg BitVec.toNat eq; rw [h7, h8] at h; omega
  · simpa using h7
  · simpa using h8

theorem entry_window_segment {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s x y : Cpu} {prior events : List Access}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s)
    (priorRun : Replay s.rip stop s prior x) (run : Replay s.rip stop x events y)
    (start : x.regs.rsp = spillAddress s 7 ∨ x.regs.rsp = spillAddress s 8)
    (window : ∀ e ∈ events, StackWindowEvent (spillAddress s 7) (spillAddress s 8) e)
    (pcs : ∀ e ∈ events, ParentSafePC s.rip e) :
    y.regs.rsp = spillAddress s 7 ∨ y.regs.rsp = spillAddress s 8 := by
  have clear := (entry_prefix_images_df entry priorRun).2
  apply parent_replay_window run clear start (stack_slots s entry.lower).2.1 window pcs
  intro u middle path bound
  exact (entry_prefix_images_df entry (priorRun.append path)).1

theorem entry_stationary_segment {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s x y : Cpu} {prior events : List Access}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s)
    (priorRun : Replay s.rip stop s prior x) (run : Replay s.rip stop x events y)
    (start : x.regs.rsp = spillAddress s 7)
    (window : ∀ e ∈ events, StackStationaryEvent (spillAddress s 7) e)
    (pcs : ∀ e ∈ events, ParentSafePC s.rip e) :
    y.regs.rsp = spillAddress s 7 := by
  have clear := (entry_prefix_images_df entry priorRun).2
  apply parent_replay_stationary run clear start window pcs
  intro u middle path bound
  exact (entry_prefix_images_df entry (priorRun.append path)).1

theorem Replay.cancel_left {base stop : Address} {s x y : Cpu} {left right : List Access}
    (first : Replay base stop s left x) (whole : Replay base stop s (left ++ right) y) :
    Replay base stop x right y := by
  obtain ⟨mid, before, after⟩ := whole.progress_at left.length (by simp)
  have same : x = mid := (first.same_length before (by simp)).1
  subst mid
  simpa using after

theorem entry_stack_stages {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s) :
    ∃ u v a w z t child first second,
      Replay s.rip stop s (findSetupTrace s) (findInput s) ∧
      Replay s.rip stop (findInput s) child u ∧
      Discv5.SessionFind.X86_64.Completed (findInput s) u child ∧
      Replay s.rip stop u (selectionParentTail s) v ∧
      Replay s.rip stop v (copiesTrace s.rip v first second) w ∧
      Discv5.Copy.X86_64.Entry g1 (firstCopyInput s.rip v) ∧
      Discv5.Copy.X86_64.Entry g2 (secondCopyInput s.rip a) ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput s.rip v) a first ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput s.rip a) w second ∧
      v.regs.rsp = spillAddress s 7 ∧ a.regs.rsp = spillAddress s 7 ∧
      w.regs.rsp = spillAddress s 7 ∧
      Replay s.rip stop w (tailPublicTrace s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15) z ∧
      Cursor s.rip (50 : Site) z ∧ z.regs.rsp = spillAddress s 7 ∧
      Replay s.rip stop z (exitPublicTrace s.rip w.regs.rsp) t ∧ t.rip = stop ∧
      w.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      w.regs.r12 = s.regs.rcx ∧ w.regs.r13 = s.regs.r8 ∧ w.regs.r15 = s.regs.rdi := by
  have term := expected_termination entry.termination
  have p := term.stage
  obtain ⟨u, v, child, selectedRun, childDone, frame, abi, cursor, chosen, mem, kept, df⟩ :=
    entry_selection_public p entry.lower
  have setup := reaches_find_public_replay p.live p.loaded entry.lower p.pushApart p.code.away p.findCanonical
  have baseEq : (findInput s).rip = findTarget s.rip := rfl
  have grants := (X86_64.discv5_session_find.equal.memorySafety authority (findInput s) u child p.findEntry childDone).1
  have childRun := find_replay_lift_at_stop p.findEntry baseEq (by simpa only [baseEq] using childDone.1)
    (fun _ _ => rfl) grants p.findStop
  have scanRun : Replay s.rip stop u (selectionParentTail s) v := by
    exact (setup.append childRun).cancel_left selectedRun
  obtain ⟨a, w, first, second, copies, firstEntry, secondEntry, firstDone, secondDone, cw,
    vbx, vbp, vsp, abp, a14, asp, w14, wsp, w12, w13, w15, frameW⟩ :=
    copy_after_selection_public p frame abi cursor chosen mem kept df
  have vHigh : v.regs.rsp = spillAddress s 7 := by
    rw [vsp, (find_input_registers s).1]
    simp only [spillAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (s.regs.rsp + ·) (by decide)
  have aHigh : a.regs.rsp = spillAddress s 7 := asp.trans vHigh
  have wHigh : w.regs.rsp = spillAddress s 7 := wsp.trans vHigh
  have valid := (selected_address_bounds s p.tableNonzero p.tableValid).2
  have codeApart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      s.rip + BitVec.ofNat 64 n ≠ w.regs.r14 + off + BitVec.ofNat 64 m := by
    simpa [w14] using term.tailCode
  obtain ⟨k1, k2, k3, k4, kz, z, tailRun, cz, m1, m2, m3, m4, mz, mt, zr, zkeep⟩ :=
    write_tail_public valid w14 cw p.code.away codeApart
  have zHigh : z.regs.rsp = spillAddress s 7 := zkeep.2.2.2.2.2.trans wHigh
  obtain ⟨t, tailExit, stopPC⟩ := tail_after_copies_public term cw chosen a14 w14 vsp wsp frameW
  have exitRun := tailRun.cancel_left tailExit
  exact ⟨u, v, a, w, z, t, child, first, second, setup, childRun, childDone, scanRun,
    copies, firstEntry, secondEntry, firstDone, secondDone, vHigh, aHigh, wHigh,
    tailRun, cz, zHigh, exitRun, stopPC, w14, w12, w13, w15⟩

theorem entry_stack_prefix {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s x : Cpu} {before : List Access}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s)
    (partRun : Replay s.rip stop s before x) (away : x.rip ≠ stop) :
    s.regs.rsp.toNat - 128 ≤ x.regs.rsp.toNat ∧ x.regs.rsp.toNat ≤ s.regs.rsp.toNat := by
  obtain ⟨u, v, a, w, z, t, child, first, second, setup, childRun, childDone, scanRun,
    copies, firstEntry, secondEntry, firstDone, secondDone, vHigh, aHigh, wHigh,
    tailRun, cz, zHigh, exitRun, stopPC, w14, w12, w13, w15⟩ := entry_stack_stages entry
  let run1 := setup.append childRun
  let run2 := run1.append scanRun
  let run3 := run2.append copies
  let run4 := run3.append tailRun
  have complete := run4.append exitRun
  have total := partRun.bounded_by_finished complete stopPC
  have setupLen : (findSetupTrace s).length = 13 := by simp [findSetupTrace, prepareFindTrace, prologue_trace_length]
  by_cases early : before.length ≤ 13
  · exact setup_prefix_stack entry partRun early
  have enough : (findSetupTrace s).length ≤ before.length := by omega
  obtain ⟨q1, before1, after1⟩ := partRun.progress_at (findSetupTrace s).length enough
  have eq1 : q1 = findInput s := (before1.same_length setup (by simp [enough])).1
  subst q1
  by_cases inChild : (before.drop (findSetupTrace s).length).length ≤ child.length
  · have h := find_parent_prefix_stack (expected_stage entry.termination.stage).findEntry rfl
        (find_input_upper s entry.lower) childDone (expected_stage entry.termination.stage).findStop after1 inChild
    have sp := (find_input_registers s).1
    have lower := entry.lower
    have enough64 : (64#64).toNat ≤ s.regs.rsp.toNat := by change 64 ≤ s.regs.rsp.toNat; omega
    rw [sp, BitVec.toNat_sub_of_le enough64] at h
    change s.regs.rsp.toNat - 64 - 64 ≤ x.regs.rsp.toNat ∧ x.regs.rsp.toNat ≤ s.regs.rsp.toNat - 64 + 8 at h
    omega
  have enoughChild : child.length ≤ (before.drop (findSetupTrace s).length).length := by omega
  obtain ⟨q2, before2, after2⟩ := after1.progress_at child.length enoughChild
  have eq2 : q2 = u := (before2.same_length childRun (by simp only [List.length_take]; exact Nat.min_eq_left enoughChild)).1
  subst q2
  let rest2 := (before.drop (findSetupTrace s).length).drop child.length
  by_cases inScan : rest2.length ≤ (selectionParentTail s).length
  · obtain ⟨suffix, split, _⟩ := after2.prefix_replay scanRun inScan
    have props := selection_parent_window (expected_stage entry.termination.stage)
    have pcs := selection_parent_pc s
    have member {e : Access} (h : e ∈ rest2) : e ∈ selectionParentTail s := by
      rw [split]; exact List.mem_append_left suffix h
    have uHigh : u.regs.rsp = spillAddress s 7 := by
      have sp := childDone
      have abi := (X86_64.discv5_session_find.equal.abi authority (findInput s) u child
        (expected_stage entry.termination.stage).findEntry childDone).2.1
      rw [abi, (find_input_registers s).1]
      simp only [spillAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (s.regs.rsp + ·) (by decide)
    have h := entry_window_segment entry run1 after2 (Or.inl uHigh)
      (fun e he => props e (member he)) (fun e he => pcs e (member he))
    rcases h with high | low
    · rw [high, (stack_slots s entry.lower).2.2.2.1]; omega
    · rw [low, (stack_slots s entry.lower).2.2.2.2]; omega
  have enoughScan : (selectionParentTail s).length ≤ rest2.length := by omega
  obtain ⟨q3, before3, after3⟩ := after2.progress_at (selectionParentTail s).length enoughScan
  have eq3 : q3 = v := (before3.same_length scanRun (by simp only [List.length_take]; exact Nat.min_eq_left enoughScan)).1
  subst q3
  let rest3 := rest2.drop (selectionParentTail s).length
  by_cases inCopies : rest3.length ≤ (copiesTrace s.rip v first second).length
  · obtain ⟨suffix, split, _⟩ := after3.prefix_replay copies inCopies
    have h := copies_window_pc firstEntry secondEntry firstDone secondDone vHigh aHigh
      (stack_slots s entry.lower).1 (stack_slots s entry.lower).2.2.1
    have member {e : Access} (he : e ∈ rest3) : e ∈ copiesTrace s.rip v first second := by
      rw [split]; exact List.mem_append_left suffix he
    have result := entry_window_segment entry run2 after3 (Or.inl vHigh)
      (fun e he => h.1 e (member he)) (fun e he => h.2 e (member he))
    rcases result with high | low
    · rw [high, (stack_slots s entry.lower).2.2.2.1]; omega
    · rw [low, (stack_slots s entry.lower).2.2.2.2]; omega
  have enoughCopies : (copiesTrace s.rip v first second).length ≤ rest3.length := by omega
  obtain ⟨q4, before4, after4⟩ := after3.progress_at (copiesTrace s.rip v first second).length enoughCopies
  have eq4 : q4 = w := (before4.same_length copies (by simp only [List.length_take]; exact Nat.min_eq_left enoughCopies)).1
  subst q4
  let rest4 := rest3.drop (copiesTrace s.rip v first second).length
  by_cases inTail : rest4.length ≤ (tailPublicTrace s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15).length
  · obtain ⟨suffix, split, _⟩ := after4.prefix_replay tailRun inTail
    have window := tail_original_stationary entry w14 w12 w13 w15
    have pcs := tail_trace_pc s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15
    have member {e : Access} (he : e ∈ rest4) : e ∈ tailPublicTrace s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15 := by
      rw [split]; exact List.mem_append_left suffix he
    have result := entry_stationary_segment entry run3 after4 wHigh
      (fun e he => window e (member he)) (fun e he => pcs e (member he))
    rw [result, (stack_slots s entry.lower).2.2.2.1]; omega
  have enoughTail : (tailPublicTrace s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15).length ≤ rest4.length := by omega
  obtain ⟨q5, before5, after5⟩ := after4.progress_at (tailPublicTrace s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15).length enoughTail
  have eq5 : q5 = z := (before5.same_length tailRun (by simp only [List.length_take]; exact Nat.min_eq_left enoughTail)).1
  subst q5
  let rest5 := rest4.drop (tailPublicTrace s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15).length
  have exitLen : (exitPublicTrace s.rip w.regs.rsp).length = 9 := by simp [exitPublicTrace, restorePublicTrace]
  have remaining : rest5.length ≤ 9 := by
    simp only [run1, run2, run3, run4, List.length_append] at total
    simp only [rest5, rest4, rest3, rest2, List.length_drop, setupLen] at *
    rw [exitLen] at total
    omega
  have less : rest5.length ≤ 8 := by
    by_cases bound : rest5.length ≤ 8
    · exact bound
    · have equal : rest5.length = 9 := by omega
      have same := (after5.same_length exitRun (by rw [equal, exitLen])).1
      exact (away (same ▸ stopPC)).elim
  apply exit_prefix_stack cz (expected_stage entry.termination.stage).code.away entry.lower _ after5 less
  simpa [spillAddress] using zHigh
end Discv5.SessionPut.X86_64
