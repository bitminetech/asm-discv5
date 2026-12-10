import Proofs.Discv5SetEndpointRISCV64StackMotion
import Proofs.Discv5SetEndpointRISCV64ReplayPeer

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem copy_stack_motion_eq_none (base : Address) (e : Discv5.Copy.RISCV64.Access)
    {offset : Nat} (fit : offset < 20)
    (pc : e.pc = Discv5.EntrySet.RISCV64.copyPC base + BitVec.ofNat 64 offset) :
    entryStackMotion base (Discv5.EntrySet.RISCV64.copyAccess e) = none := by
  have h : ∀ i : Fin 20,
      -(4464#64) + BitVec.ofNat 64 i ≠ 0#64 ∧
      -(4464#64) + BitVec.ofNat 64 i ≠ 250#64 := by decide +kernel
  have bounds := h ⟨offset,fit⟩
  change (if e.pc = base then some (-112) else if e.pc = base + 250#64 then some 112 else none) = none
  rw [pc,Discv5.EntrySet.RISCV64.copyPC,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have alloc : base + (-(4464#64) + BitVec.ofNat 64 offset) ≠ base := by
    intro eq
    exact bounds.1 ((BitVec.add_right_inj base).mp (eq.trans (BitVec.add_zero _).symm))
  simp only [if_neg alloc,BitVec.add_right_inj,if_neg bounds.2]

private theorem copy_retires_no_motion {s t : Machine} {base : Address}
    {trace : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC base) s trace t) :
    ∀ e ∈ trace, entryStackMotion base (Discv5.EntrySet.RISCV64.copyAccess e) = none := by
  induction run with
  | done => simp
  | next site member pc fetched decoded retired kept rest ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | seen
    · exact copy_stack_motion_eq_none base _ (Discv5.Copy.RISCV64.siteBound member) rfl
    · exact ih e seen

private theorem filterMap_none {α β : Type} {f : α → Option β} {trace : List α}
    (empty : ∀ e ∈ trace, f e = none) : trace.filterMap f = [] := by
  induction trace with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons,empty a List.mem_cons_self]
    exact ih (fun e seen => empty e (List.mem_cons_of_mem _ seen))

def traceStackDelta (base : Address) (trace : List Event) : Int :=
  (trace.filterMap (stackMotion base)).sum

def StackSegment (base stop : Address) (s : Machine) (trace : List Event) : Prop :=
  ∀ n u, n ≤ trace.length → NativeRun stop s n u →
    u.regs.get? .x2 = stackDifference (some (traceStackDelta base (trace.take n))) (s.regs.get? .x2)

private theorem no_stack_delta {base : Address} {trace : List Event}
    (flat : ∀ e ∈ trace, stackMotion base e = none) (n : Nat) :
    traceStackDelta base (trace.take n) = 0 := by
  rw [traceStackDelta,filterMap_none (fun e he => flat e (List.mem_of_mem_take he))]
  rfl

private theorem StackSegment.empty (base stop : Address) (s : Machine) : StackSegment base stop s [] := by
  intro n u fit part
  cases part
  · cases s.regs.get? .x2 <;> simp [stackDifference,traceStackDelta]
  · simp at fit

private theorem StackSegment.single {base stop : Address} {s t : Machine} {e : Event}
    (step : NativeObservation base s e t)
    (shift : t.regs.get? .x2 = stackDifference (stackMotion base e) (s.regs.get? .x2)) :
    StackSegment base stop s [e] := by
  intro n u fit part
  cases part with
  | done => cases s.regs.get? .x2 <;> simp [stackDifference,traceStackDelta]
  | @next before after final k _ actual tail =>
    have zero : k = 0 := by simp at fit; omega
    subst k
    have same := step.step.deterministic actual
    subst after
    cases tail
    rw [shift]
    cases h : stackMotion base e <;> simp [traceStackDelta,h,stackDifference]

private theorem StackSegment.append {base stop : Address} {s t : Machine} {head tail : List Event}
    (actual : NativeRun stop s head.length t)
    (left : StackSegment base stop s head)
    (right : StackSegment base stop t tail) : StackSegment base stop s (head ++ tail) := by
  intro n u fit part
  rw [List.take_append]
  by_cases cut : n ≤ head.length
  · rw [show n - head.length = 0 by omega,List.take_zero,List.append_nil]
    exact left n u cut part
  · obtain ⟨boundary,first,after⟩ := part.splitAt head.length (by omega)
    have same := actual.same_length first
    subst boundary
    have firstSP := left head.length t (by omega) actual
    rw [List.take_length] at firstSP
    have bound : n - head.length ≤ tail.length := by simp only [List.length_append] at fit; omega
    rw [right _ u bound after,firstSP,List.take_of_length_le (l := head) (by omega)]
    simp only [traceStackDelta,List.filterMap_append,List.sum_append,stackDifference,Option.getD_some,
      BitVec.ofInt_add,Option.map_map,Function.comp_def,BitVec.add_assoc]

private theorem copy_stack_segment {s t : Machine} {base stop : Address}
    {trace : List Discv5.Copy.RISCV64.Access}
    (call : Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s trace t) :
    StackSegment base stop s (trace.map (fun e => Event.entrySet (Discv5.EntrySet.RISCV64.copyAccess e))) := by
  intro n u fit part
  rw [no_stack_delta (n := n) (by
    intro e seen
    obtain ⟨old,member,rfl⟩ := List.mem_map.mp seen
    exact copy_retires_no_motion call old member),copy_native_prefix_stack call part (by simpa using fit)]
  cases s.regs.get? .x2 <;> simp [stackDifference]

private theorem store_stack_segment {s t : Machine} {base stop : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access}
    (call : Discv5.StoreBE.RISCV64.Retires (storeBEPC base) s trace t) :
    StackSegment base stop s (trace.map Event.storeBE) := by
  intro n u fit part
  rw [no_stack_delta (n := n) (by
    intro e seen
    obtain ⟨old,member,rfl⟩ := List.mem_map.mp seen
    rfl),store_native_prefix_stack call part (by simpa using fit)]
  cases s.regs.get? .x2 <;> simp [stackDifference]

private theorem entry_replay_stack {p : Placement} {initial s t : Machine} {base stop : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (run : Discv5.EntrySet.RISCV64.Replay (entrySetPC base) stop s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (.entrySet e))
    (alignment : ∀ e ∈ trace, WordEventAligned (.entrySet e)) :
    StackSegment base (link initial) s (trace.map Event.entrySet) ∧ Frame p initial t := by
  induction run with
  | done => exact ⟨StackSegment.empty _ _ _,frame⟩
  | @next s u t tail i pc inside fetched decoded retired rest ih =>
    have h := entry_site_result entry frame pc retired (grants _ List.mem_cons_self) (alignment _ List.mem_cons_self)
    obtain ⟨tailRun,endFrame⟩ := ih h.frame (fun e mem => grants e (List.mem_cons_of_mem _ mem))
      (fun e mem => alignment e (List.mem_cons_of_mem _ mem))
    have away : s.regs.get? .PC ≠ some (link initial) := by
      rw [pc]
      exact fun eq => entry_away entry i (Option.some.inj eq)
    have orig : NativeObservation base s _ u := .entrySet i pc fetched decoded retired
    have first := StackSegment.single (stop := link initial) orig (entry_stack_motion pc h retired)
    exact ⟨first.append (.next away orig.step (.done _)) tailRun,endFrame⟩
  | @copy s u t copied tail offset linked pc inside callerLink executed returned rest ih =>
    have after := copy_retires_frame entry frame executed.retires
      (fun e mem => grants _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,mem,rfl⟩)))
    obtain ⟨tailRun,endFrame⟩ := ih after
      (fun e mem => grants e (List.mem_append_right _ mem))
      (fun e mem => alignment e (List.mem_append_right _ mem))
    have native := copy_guarded (copy_away entry) executed.retires
    have first := copy_stack_segment (stop := link initial) (base := base) executed.retires
    exact ⟨by simpa only [List.map_append,List.map_map,Function.comp_def] using
      first.append (by simpa using native) tailRun,endFrame⟩

theorem Replay.stackSegment {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Event} (entry : Entry p initial base) (frame : Frame p initial s)
    (run : Replay p base (link initial) s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base e)
    (alignment : ∀ e ∈ trace, WordEventAligned e) :
    StackSegment base (link initial) s trace ∧ Frame p initial t := by
  induction run with
  | done => exact ⟨StackSegment.empty _ _ _,frame⟩
  | @next s u t tail i pc inside fetched decoded retired rest ih =>
    have h := caller_site_result entry frame pc retired (grants _ List.mem_cons_self) (alignment _ List.mem_cons_self)
    obtain ⟨tailRun,endFrame⟩ := ih h.frame (fun e mem => grants e (List.mem_cons_of_mem _ mem))
      (fun e mem => alignment e (List.mem_cons_of_mem _ mem))
    have away : s.regs.get? .PC ≠ some (link initial) := by
      rw [pc]
      exact fun eq => inside (Option.some.inj eq)
    have orig : NativeObservation base s _ u := .caller i pc fetched decoded retired
    have first := StackSegment.single (stop := link initial) orig (caller_stack_motion pc h retired)
    exact ⟨first.append (.next away orig.step (.done _)) tailRun,endFrame⟩
  | @entrySet s u t child tail offset linked pc inside callerLink ready executed returned rest ih =>
    obtain ⟨childRun,after⟩ := entry_replay_stack entry frame executed.1
      (fun e member => grants _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,member,rfl⟩)))
      (fun e member => alignment _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,member,rfl⟩)))
    obtain ⟨tailRun,endFrame⟩ := ih after
      (fun e mem => grants e (List.mem_append_right _ mem))
      (fun e mem => alignment e (List.mem_append_right _ mem))
    have head := entry_guarded (entry_away entry) (copy_away entry) executed.1
    exact ⟨childRun.append (by simpa using head) tailRun,endFrame⟩
  | @storeBE s u t child tail pc inside callerLink ready executed returned rest ih =>
    obtain ⟨after,_,_⟩ := store_replay_frame frame ready executed
      (fun e member => grants _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,member,rfl⟩)))
    obtain ⟨tailRun,endFrame⟩ := ih after
      (fun e mem => grants e (List.mem_append_right _ mem))
      (fun e mem => alignment e (List.mem_append_right _ mem))
    have head := store_guarded (store_away entry) executed.retires
    exact ⟨(store_stack_segment executed.retires).append (by simpa using head) tailRun,endFrame⟩

end Discv5.SetEndpoint.RISCV64
