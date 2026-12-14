import Models.Discv5ShellSendX86_64WindowsTrace
import Proofs.Discv5ShellSendX86_64WindowsMemory
import Proofs.Discv5ShellSendX86_64WindowsABI
import Proofs.Discv5ShellSendX86_64LinuxPrepare
import Proofs.Discv5ShellSendX86_64LinuxEvent

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux
  (eventWord eventMemory actionKind actionRegion eventRegion)
open Discv5.Bucket.X86_64 (spillAddress)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false


def allocate (s : Cpu) : Cpu :=
  let u := afterPush s 6
  {u with
    regs := {u.regs with rsp := localSP s}
    flags := Flags.sub .q u.regs.rsp 184 u.flags
    rip := s.rip + 17}

def moveArgs (s : Cpu) (n : Nat) : Cpu :=
  let u := allocate s
  {u with
    regs := {u.regs with
      rbx := if n > 0 then s.regs.rdi else u.regs.rbx
      rbp := if n > 1 then s.regs.rsi else u.regs.rbp
      r12 := if n > 2 then s.regs.rdx else u.regs.r12}
    rip := s.rip + BitVec.ofNat 64 (17 + 3*n)}

def afterEvent (s : Cpu) (n : Nat) : Cpu :=
  let u := moveArgs s 3
  {u with
    mem := eventMemory s n
    rip := s.rip + BitVec.ofNat 64 windowsOffsets[10 + n]!}

def afterErrorDefault (s : Cpu) : Cpu :=
  let u := afterEvent s 3
  {u with regs := {u.regs with r13 := 10022}, rip := s.rip + 58}

def afterKindTest (s : Cpu) : Cpu :=
  let u := afterErrorDefault s
  {u with flags := Flags.sub .q (actionKind s) 1 u.flags, rip := s.rip + 63}

theorem Replay.append {api g table socket base stop p q r s t u before after first later}
    (a : Replay api g table socket base stop p s before first q t)
    (b : Replay api g table socket base stop q t after later r u) :
    Replay api g table socket base stop p s (before ++ after) (first ++ later) r u := by
  induction a with
  | empty => exact b
  | extend edge _ ih =>
    rw [List.append_assoc, List.append_assoc]
    exact .extend edge (ih b)

theorem push_run {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (n : Nat) (fit : n ≤ 6) :
    ∃ trace, Replay api g table socket s.rip (continuation s)
        .idle s trace [] .idle (afterPush s n) ∧ trace.length = n ∧ trace = pushTrace s n := by
  induction n with
  | zero =>
    rw [first_push_state]
    exact ⟨[], .empty _ _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨trace, pre, len, written⟩ := ih (by omega)
    let slot : WrapperSite := ⟨n, by change n < 45; omega⟩
    have frame : Frame api s (afterPush s n) := spill_frame entry n (by omega)
    have edge := entry.userStep frame (.wrapper slot) rfl entry.live
      (push_step s entry.live n (by omega)) .idle
    refine ⟨_, pre.append (.extend edge (.empty _ _)), by simp [len], ?_⟩
    rw [written, pushTrace]
    have instruction := (push_slot n (by omega)).1
    change pushTrace s n ++ [Observation.ordinary (observe (afterPush s n) (siteInstr slot))] = _
    rw [instruction]
    change _ ++ [ordinaryAt s windowsOffsets[n]! _ none (some (spillAddress s n - 8, 8))] = _
    have sp : spillAddress s n - (8 : Val) = spillAddress s (n+1) :=
      Discv5.Bucket.X86_64.spill_one_less s n
    rw [sp]

theorem local_run {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) :
    ∃ trace, Replay api g table socket s.rip (continuation s)
      .idle (afterPush s 6) trace [] .idle (allocate s) ∧ trace.length = 1 ∧ trace = [ordinaryAt s 10 7] := by
  have sLive : (afterPush s 6).ms = none := entry.live
  have eq : locals s = allocate s := by
    unfold locals
    change step ⟨.bin .sub .q (.reg .rsp) (.imm 184), 7⟩ (afterPush s 6) = _
    rw [Discv5.Bucket.X86_64.immediate_sub (afterPush s 6) _ _ _ sLive]
    simp [allocate, afterPush, Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
      Regs.set, spillAddress, localSP, Value.writeView_q, BitVec.sub_sub, BitVec.add_assoc,
      windowsOffsets]
  have edge := entry.userStep (t := afterPush s 6) (spill_frame entry 6 (by decide)) (.wrapper ⟨6, by decide⟩)
    rfl sLive eq .idle
  exact ⟨_, .extend edge (.empty _ _), rfl, rfl⟩

theorem move_run {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (n : Nat) (fit : n < 3) :
    ∃ trace, Replay api g table socket s.rip (continuation s)
      .idle (moveArgs s n) trace [] .idle (moveArgs s (n + 1)) ∧ trace.length = 1 ∧ trace = [ordinaryAt s (17+3*n) 3] := by
  have stable (k : Nat) : Frame api s (moveArgs s k) := spill_frame entry 6 (by decide)
  have live (k : Nat) : (moveArgs s k).ms = none := entry.live
  have which : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases which with rfl | rfl | rfl
  · have eq : step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (moveArgs s 0) = moveArgs s 1 := by
      rw [step_mov_reg_reg .q .rbx .rdi (live 0)]
      simp [moveArgs, allocate, afterPush, Regs.set, Regs.get, Cpu.getReg, Value.writeView,
        Value.trunc_q, BitVec.add_assoc]
    exact ⟨_, .extend (entry.userStep (stable 0) (.wrapper ⟨7, by decide⟩) rfl (live 0) eq .idle)
      (.empty _ _), rfl, rfl⟩
  · have eq : step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (moveArgs s 1) = moveArgs s 2 := by
      rw [step_mov_reg_reg .q .rbp .rsi (live 1)]
      simp [moveArgs, allocate, afterPush, Regs.set, Regs.get, Cpu.getReg, Value.writeView,
        Value.trunc_q, BitVec.add_assoc]
    exact ⟨_, .extend (entry.userStep (stable 1) (.wrapper ⟨8, by decide⟩) rfl (live 1) eq .idle)
      (.empty _ _), rfl, rfl⟩
  · have eq : step ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ (moveArgs s 2) = moveArgs s 3 := by
      rw [step_mov_reg_reg .q .r12 .rdx (live 2)]
      simp [moveArgs, allocate, afterPush, Regs.set, Regs.get, Cpu.getReg, Value.writeView,
        Value.trunc_q, BitVec.add_assoc]
    exact ⟨_, .extend (entry.userStep (stable 2) (.wrapper ⟨9, by decide⟩) rfl (live 2) eq .idle)
      (.empty _ _), rfl, rfl⟩

theorem event_frame {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (n : Nat) (fit : n ≤ 3) :
    Frame api s (afterEvent s n) := by
  induction n with
  | zero => exact spill_frame entry 6 (by decide)
  | succ n ih =>
    have fitOff : 8*n + 8 ≤ 24 := by omega
    have region : (eventRegion s).Valid := entry.dataValid _ (by simp [writableRegions])
    exact write_word_frame (ih (by omega)) (fun i hi => .inr (shift_span region fitOff i hi))

theorem event_run {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (n : Nat) (fit : n < 3) :
    ∃ trace, Replay api g table socket s.rip (continuation s)
      .idle (afterEvent s n) trace [] .idle (afterEvent s (n + 1)) ∧ trace.length = 1 ∧ trace = [eventTrace s n] := by
  let site : WrapperSite := ⟨10+n, by change 10+n < 45; omega⟩
  let insn : Instr := ⟨.mov .q (.mem {base := some .r12, disp := BitVec.ofNat 64 (8*n)})
      (.imm (eventWord n)), if n = 0 then 8 else 9⟩
  have code : (Site.wrapper site).instruction = insn := by
    have which : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases which with rfl | rfl | rfl <;> rfl
  have pc : (afterEvent s n).rip = (Site.wrapper site).address s.rip := by
    have which : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases which with rfl | rfl | rfl <;> rfl
  have live : (afterEvent s n).ms = none := entry.live
  have exec : step (Site.wrapper site).instruction (afterEvent s n) = afterEvent s (n + 1) := by
    rw [code]
    have which : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases which with rfl | rfl | rfl <;>
      simp [insn, step, Cpu.stopped, entry.live, allocate, afterPush,
        Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, wellFormed2, Operand.isMem,
        Ea.addr, Ea.offset, afterEvent, moveArgs, eventMemory, eventWord, Regs.get, BitVec.add_assoc, windowsOffsets]
  refine ⟨_, .extend (entry.userStep (event_frame entry n (by omega)) (.wrapper site) pc live exec .idle)
    (.empty _ _), rfl, ?_⟩
  change siteInstr site = insn at code
  change [Observation.ordinary (observe (afterEvent s n) (siteInstr site))] = _
  rw [code]
  have r12 : (afterEvent s n).regs.get .r12 = s.regs.rdx := rfl
  have address : (Ea.addr {base := some .r12, disp := BitVec.ofNat 64 (8*n)}
      (afterEvent s n) ((afterEvent s n).rip + BitVec.ofNat 64 insn.len)) =
      s.regs.rdx + BitVec.ofNat 64 (8*n) := by
    simp [Ea.addr, Ea.offset, r12]
  change [Observation.ordinary ⟨(afterEvent s n).rip, insn.len, none,
    some (Ea.addr _ (afterEvent s n) _, 8)⟩] = _
  rw [address, pc]
  rfl

theorem preamble {api g table socket act s} (entry : ScopedEntry api g table socket act s) :
    ∃ trace, Replay api g table socket s.rip (continuation s)
      .idle s trace [] .idle (afterEvent s 3) ∧ trace.length = 13 ∧ trace = headTrace s := by
  obtain ⟨_, pushes, np, at_np⟩ := push_run entry 6 (by decide)
  obtain ⟨_, allocation, na, at_na⟩ := local_run entry
  obtain ⟨_, move0, nm0, at_nm0⟩ := move_run entry 0 (by decide)
  obtain ⟨_, move1, nm1, at_nm1⟩ := move_run entry 1 (by decide)
  obtain ⟨_, move2, nm2, at_nm2⟩ := move_run entry 2 (by decide)
  obtain ⟨_, event0, ne0, at_ne0⟩ := event_run entry 0 (by decide)
  obtain ⟨_, event1, ne1, at_ne1⟩ := event_run entry 1 (by decide)
  obtain ⟨_, event2, ne2, at_ne2⟩ := event_run entry 2 (by decide)
  refine ⟨_, pushes.append (allocation.append (move0.append (move1.append (move2.append
    (event0.append (event1.append event2)))))), ?_, ?_⟩
  · simp [np, na, nm0, nm1, nm2, ne0, ne1, ne2]
  · rw [at_np, at_na, at_nm0, at_nm1, at_nm2, at_ne0, at_ne1, at_ne2]
    rfl

theorem ScopedEntry.siteCanonical {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (site : Site) :
    canonical (site.address s.rip) = true := by
  have byte := entry.site_byte site 0 site.positive
  change (site.region s.rip).Contains (site.address s.rip + 0#64) at byte
  rw [BitVec.add_zero] at byte
  exact (entry.codeGrant _ (site.codeMem s.rip) _ byte).2

def startingBranch (s : Cpu) : Cpu :=
  (afterKindTest s).setRip (s.rip + (if actionKind s = 1#64 then 65 else 141))

theorem dispatch {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) :
    ∃ trace, Replay api g table socket s.rip (continuation s)
      .idle (afterEvent s 3) trace [] .idle (startingBranch s) ∧ trace.length = 3 ∧ trace = dispatchTrace s := by
  have live0 : (afterEvent s 3).ms = none := entry.live
  have live1 : (afterErrorDefault s).ms = none := entry.live
  have live2 : (afterKindTest s).ms = none := entry.live
  have stable := event_frame entry 3 (by decide)
  have default : step ⟨.mov .d (.reg .r13) (.imm 10022), 6⟩ (afterEvent s 3) = afterErrorDefault s := by
    rw [step_mov_reg_imm .d .r13 10022 live0]
    simp [afterErrorDefault, afterEvent, Regs.set, Regs.get, Value.writeView, Value.trunc,
      BitVec.add_assoc, windowsOffsets, Size.mask]
  let ea : Ea := {base := some .rbp, disp := 8}
  have cmp : step ⟨.bin .cmp .q (.mem ea) (.imm 1), 5⟩ (afterErrorDefault s) = afterKindTest s := by
    have span : 8 + 8 ≤ (actionRegion s act).size := by cases act <;> simp [actionRegion] <;> omega
    have word := action_word entry (t := afterErrorDefault s) stable 8 span
    rw [step_cmp_mem_imm .q ea 1 live1 rfl]
    have rbp : (afterErrorDefault s).regs.get .rbp = s.regs.rsi := rfl
    have address : ea.addr (afterErrorDefault s) ((afterErrorDefault s).rip + 5#64) =
        s.regs.rsi + 8#64 := by
      simp [ea, Ea.addr, Ea.offset, rbp]
    rw [address, word, Value.trunc_q]
    simp [afterKindTest, afterErrorDefault, actionKind, BitVec.add_assoc]
  have canonical : canonical ((afterKindTest s).rip + 2 + 76) = true := by
    change canonical (s.rip + 63 + 2 + 76) = true
    rw [BitVec.add_assoc, BitVec.add_assoc]
    let site : Site := .wrapper ⟨35, by decide⟩
    exact entry.siteCanonical site
  have condition : Cc.ne.eval (afterKindTest s).flags = decide (actionKind s ≠ 1#64) := by
    simp only [afterKindTest, Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
    by_cases h : actionKind s = 1#64
    · simp [h]
    · simp [h, BitVec.sub_eq_iff_eq_add, beq_iff_eq]
  have branch : step ⟨.jcc .ne 76, 2⟩ (afterKindTest s) = startingBranch s := by
    rw [step_jcc .ne 76 live2 (fun _ => canonical), condition]
    by_cases h : actionKind s = 1#64 <;> simp [h, startingBranch, afterKindTest, Cpu.setRip, BitVec.add_assoc]
  have startFrame : Frame api s (afterEvent s 3) := stable
  have defaultFrame : Frame api s (afterErrorDefault s) := stable
  have compareFrame : Frame api s (afterKindTest s) := stable
  have x := entry.userStep startFrame (.wrapper ⟨13, by decide⟩) rfl live0 default .idle
  have y := entry.userStep defaultFrame (.wrapper ⟨14, by decide⟩) rfl live1 cmp .idle
  have z := entry.userStep compareFrame (.wrapper ⟨15, by decide⟩) rfl live2 branch .idle
  refine ⟨_, .extend x (.extend y (.extend z (.empty _ _))), rfl, ?_⟩
  change [Observation.ordinary ⟨(afterEvent s 3).rip, 6, none, none⟩,
    .ordinary ⟨(afterErrorDefault s).rip, 5, some (ea.addr (afterErrorDefault s) ((afterErrorDefault s).rip + 5), 8), none⟩,
    .ordinary ⟨(afterKindTest s).rip, 2, none, none⟩] = _
  have rbp : (afterErrorDefault s).regs.get .rbp = s.regs.rsi := rfl
  have address : ea.addr (afterErrorDefault s) ((afterErrorDefault s).rip + 5) = s.regs.rsi + 8 := by
    simp [ea, Ea.addr, Ea.offset, rbp]
  rw [address]
  simp [dispatchTrace, ordinaryAt, afterKindTest, afterErrorDefault, afterEvent, windowsOffsets, BitVec.add_assoc]


theorem stack_separate_event {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) :
    (frame s.regs.rsp).Disjoint (eventRegion s) :=
  (List.pairwise_cons.mp entry.writesPairwise).1 _ (by simp)

theorem initialized_saved {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (n : Nat) (fit : n ≤ 3) :
    Linux.Saved s (afterEvent s n) := by
  intro i used
  induction n with
  | zero => exact Linux.saved_word (s := s) (Nat.le_trans (by decide) entry.stackRoom) 6 (by decide) used
  | succ n ih =>
    have eq : (eventMemory s (n+1)).readSize .q (spillAddress s (i+1)) =
        (eventMemory s n).readSize .q (spillAddress s (i+1)) := by
      apply Discv5.Bucket.X86_64.read_word_unchanged
      intro j hj
      have stack := spill_span entry (n := i+1) (i := j) (by omega) (by omega) hj
      apply Discv5.Bucket.X86_64.writeN_outside
      intro q hq same
      have event : (eventRegion s).Contains (s.regs.rdx + BitVec.ofNat 64 (8*n) + BitVec.ofNat 64 q) :=
        shift_span (r := eventRegion s) (entry.dataValid _ (by simp [writableRegions])) (width := 8)
          (by change 8*n + 8 ≤ 24; omega) q hq
      exact stack_separate_event entry _ stack (same ▸ event)
    exact eq.trans (ih (by omega))

end Discv5.ShellSend.X86_64.Windows
