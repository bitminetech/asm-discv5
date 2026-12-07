import Proofs.Discv5ActionRISCV64Emit

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Access stack stackPointer slotAddress snapshot savedGpr
  saved_put spillMemory view patchWord patch_word_outside put_replace pushState push_sp push_mem)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

structure Ready (p : Placement) (base : Address) (s u : Machine) : Prop where
  pc : u.regs.get? .PC = some (returnPath base)
  sp : u.regs.get? .x2 = some (stack s).base
  frame : Frame p s u
  words : ∀ i < 13, readWord p u (slotAddress s i) = snapshot s i

theorem frame_stack_alias_absent {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) {a b : Address} (stk : (stack s).Contains a)
    (out : (bufferLoan p s).Contains b) : p.physical a ≠ p.physical b := by
  intro eq
  have same := entry.platform.writeDistinct a b (.inl stk) (.inr out) eq
  exact (entry.stackApart a stk).2.2 (same.symm ▸ out)

theorem word_agrees {p : Placement} {u v : Machine} {a : Address}
    (same : ∀ j < 8, v.mem[(p.physical (a + BitVec.ofNat 64 j)).toNat]? =
      u.mem[(p.physical (a + BitVec.ofNat 64 j)).toNat]?) : readWord p v a = readWord p u a := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit fit
  have within : bit / 8 < 8 := by omega
  have low : bit % 8 < 8 := by omega
  have mix : 8 * (bit / 8) + bit % 8 = bit := by omega
  have left := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p v) a (bit / 8) within)
  have right := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p u) a (bit / 8) within)
  dsimp only at left right
  rw [BitVec.getLsbD_extractLsb'] at left right
  simp only [low, decide_true, Bool.true_and, mix] at left right
  unfold readWord
  rw [left, right]
  change ((v.mem[(p.physical (a + BitVec.ofNat 64 (bit / 8))).toNat]?).getD (0#8)).getLsbD (bit % 8) =
    ((u.mem[(p.physical (a + BitVec.ofNat 64 (bit / 8))).toNat]?).getD (0#8)).getLsbD (bit % 8)
  rw [same _ within]

theorem store_off_stack {p : Placement} {extent : Nat} {s u : Machine} {base a value : Address}
    (entry : Entry p extent s base) (i : SiteIndex) (owned : Span (bufferLoan p s) a 8)
    (alignment : a.toNat % 8 = 0) {b : Address} (stk : (stack s).Contains b) :
    (afterStore p base i u a value).mem[(p.physical b).toNat]? = u.mem[(p.physical b).toNat]? := by
  have all (j : Nat) (fit : j < 8) := entry.platform.contiguous a (fun n hn => .inr (owned n hn)) alignment j fit
  change (patchWord (advance base i u) (p.physical a) value).mem[(p.physical b).toNat]? = _
  apply patch_word_outside
  intro j fit
  rw [← all j fit]
  exact frame_stack_alias_absent entry stk (owned j fit)

theorem before_call_words {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (i : Nat) (fit : i < 13) :
    readWord p (entered p s base) (slotAddress s i) = snapshot s i := by
  have original := saved_word (t := pushState p s base 13) entry (push_mem p s base 13) i fit
  refine (word_agrees (u := pushState p s base 13) ?_).trans original
  intro j hj
  have owned := (spill_slot entry i fit).1 j hj
  have kept := store_off_stack entry 27 (count_span entry) (count_aligned entry)
    (u := readyCount p s base) (value := newCount p s) owned
  change (storedCount p s base).mem[_]? = (pushState p s base 13).mem[_]?
  rw [storedCount, kept]
  rfl

theorem finished_words {p : Placement} {extent : Nat} {s v : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (space : size s ≤ available p s)
    {trace : List Discv5.Zero.RISCV64.Access}
    (ran : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v trace)
    (i : Nat) (fit : i < 13) : readWord p (emitted p s base v) (slotAddress s i) = snapshot s i := by
  refine (word_agrees (u := entered p s base) ?_).trans (before_call_words entry i fit)
  intro j hj
  let a := slotAddress s i + BitVec.ofNat 64 j
  have stk : (stack s).Contains a := (spill_slot entry i fit).1 j hj
  have hi : Span (bufferLoan p s) (output p s + 8#64) 8 := output_slice entry space 8 (by decide)
  have lo : Span (bufferLoan p s) (output p s) 8 := by simpa using output_slice entry space 0 (by decide)
  have first := store_off_stack entry 31 lo (output_align entry space) (u := v) (value := argSize s) stk
  have second := store_off_stack entry 32 hi (kind_aligned entry space) (u := writtenSize p s base v)
    (value := argKind s) stk
  have child := (callee.memorySafety (zeroPlacement p) p.ordinary (target base) _ v trace
    (zero_entry entry before space) ran).2.2
  have off : ¬ Discv5.Zero.RISCV64.Backing (zeroPlacement p) (entered p s base) (p.physical a).toNat := by
    rintro ⟨k, data, equal⟩
    have ptr : Discv5.StoreBE.RISCV64.pointer (entered p s base) = output p s := by
      simp only [Discv5.StoreBE.RISCV64.pointer, (entered_args p s base).1, Option.getD_some]
    rw [child_output] at data
    rw [ptr] at equal
    exact frame_stack_alias_absent entry stk (output_span entry space k data) (BitVec.eq_of_toNat_eq equal)
  exact second.trans (first.trans (child _ off))

theorem rejected_ready {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (afterCapacity p s base)) (short : available p s < size s) :
    Ready p base s (afterCapacity p s base) := by
  have atPC : (afterCapacity p s base).regs.get? .PC = some (returnPath base) := by
    simp only [afterCapacity, if_pos short, read_put]
  have sp : (afterCapacity p s base).regs.get? .x2 = some (stack s).base := by
    simp only [afterCapacity, testState, minusCount, minusHeader, capacityLoaded, countLoaded, bufferLoaded,
      prepArgs, intoReg, advance, Gpr.write]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact push_sp p s base 13
  have same : (afterCapacity p s base).mem = (pushState p s base 13).mem := rfl
  exact ⟨atPC, sp, frame, fun i hi => saved_word entry (same.trans (push_mem p s base 13)) i hi⟩

theorem appended_ready {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (space : size s ≤ available p s)
    {trace : List Discv5.Zero.RISCV64.Access}
    (ran : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) u trace)
    (frame : Frame p s (emitted p s base u)) : Ready p base s (emitted p s base u) := by
  have kept := (callee.abi (zeroPlacement p) p.ordinary (target base) _ u trace (zero_entry entry before space) ran).1
  have sp : u.regs.get? .x2 = some (stack s).base := (kept.regs .x2 rfl).trans (entered_sp p s base)
  have afterLo := (store_keeps p base 31 u (output p s) (argSize s) .x2 (by decide) (by decide)).trans sp
  have afterHi := (store_keeps p base 32 (writtenSize p s base u) (output p s + 8#64) (argKind s)
    .x2 (by decide) (by decide)).trans afterLo
  refine ⟨emitted_pc p s base u, ?_, frame, finished_words callee entry before space ran⟩
  simp only [emitted, intoReg, Gpr.write, advance]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  exact afterHi

def restacked (s u : Machine) (base : Address) : Machine :=
  intoReg base 47 (restored s u base 13) .x2 (stackPointer s)

def returned (s u : Machine) (base : Address) : Machine :=
  put (put (restacked s u base) .nextPC (link s)) .PC (link s)

def returnTrace (s : Machine) (base : Address) : List Access :=
  restoreTrace s base 13 (by decide) ++ [plain base 47, plain base 48]

theorem restacked_saved {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (i : Nat) (fits : i < 13) :
    savedGpr (restacked s u base) i = savedGpr s i := by
  unfold restacked intoReg Gpr.write advance
  rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
    saved_put .nextPC _ _ (.inr (.inl rfl))]
  exact restored_saved entry 13 i (by decide) fits

theorem retire_return {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (f : Frame p s (restacked s u base)) :
    Replay base (link s) (restacked s u base) [plain base 48] (returned s u base) ∧
    Frame p s (returned s u base) := by
  let v := restacked s u base
  let ready := advance base 48 v
  have here : v.regs.get? .PC = some (sitePC base 48) :=
    (read_put _ .PC (fallPC base 47)).trans (congrArg some (address_eq base 47 48 rfl))
  have ra : v.regs.get? .x1 = some (link s) :=
    (restacked_saved entry 0 (by decide)).trans entry.linkReg
  have nextFrame := f.put .nextPC (fallPC base 48) (by decide)
  obtain ⟨compressed, pads⟩ := entry.platform.profile ready nextFrame.stable.1
  have aligned := halfword_aligned_of_toNat _ entry.linkAligned
  have native := run_link_return ready (link s) (fallPC base 48)
    ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _) aligned compressed pads
  have effect : (Discv5.Bucket.RISCV64.executeScalar (siteAt 48).scalar).run ready =
      .ok (.Retire_Success ()) (put v .nextPC (link s)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run ready = _
    simpa only [ready, advance, put_replace] using native
  exact ⟨retire_at entry f (site_mem 48) here effect (read_put _ _ _),
    (f.put .nextPC (link s) (by decide)).put .PC (link s) (by decide)⟩

theorem return_path {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (ready : Ready p base s u) :
    Replay base (link s) u (returnTrace s base) (returned s u base) ∧ Frame p s (returned s u base) := by
  let v := restored s u base 13
  have restore := restore_path entry ready.frame ready.pc ready.sp ready.words 13 (by decide)
  have frame := restored_frame (base := base) ready.frame 13
  have pc : v.regs.get? .PC = some (sitePC base 47) := restored_pc ready.pc 13
  have sp := (restored_keep s u base 13 .x2 (.inl rfl)).trans ready.sp
  have total : (stack s).base + (112 : BitVec 12).signExtend 64 = stackPointer s := BitVec.sub_add_cancel _ _
  have release := immediate_at (u := v) entry frame 47 pc .x2 .x2 112 _ _ rfl sp total
  have restoredFrame := IntoReg.frame frame base 47 .x2 (stackPointer s) (by decide)
  obtain ⟨last, final⟩ := retire_return entry restoredFrame
  exact ⟨restore.append (release.append last), final⟩

end Discv5.Action.RISCV64
