import Proofs.Discv5ShellReceiveARM64LinuxPrologue
import Equal.Discv5ShellNowARM64Linux

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)

private theorem region_of_within {b a : Address} {size : Nat}
    (valid : (Region.mk b size).Valid) (atAddr : Discv5.ShellSockaddr.ARM64.Within b size a) :
    (Region.mk b size).Contains a := by
  obtain ⟨i, fit, rfl⟩ := atAddr
  exact Discv5.Bucket.ARM64.offset_in valid fit

private theorem clock_loaded {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) : Discv5.ShellNow.ARM64.Linux.ImageLoaded (clockBase s.pc) t.mem := by
  intro i
  obtain ⟨aligned, exec, word⟩ := e.clock i
  have region : (clockCode s).Valid := e.regions _ (by simp [executableRegions])
  have same (j : Nat) (fit : j < 4) :
      t.mem.cells (Discv5.ShellNow.ARM64.Linux.sitePC (clockBase s.pc) i + BitVec.ofNat 64 j) =
        s.mem.cells (Discv5.ShellNow.ARM64.Linux.sitePC (clockBase s.pc) i + BitVec.ofNat 64 j) := by
    apply frame_immutable e stable (r := clockCode s) (by simp [executableRegions])
    apply offset_span region (off := 4 * i.val) (width := 4) ?_ j fit
    change 4 * i.val + 4 ≤ 68
    have hi := i.isLt
    omega
  exact ⟨aligned, (allPerm_same _ _ _ same).trans exec, (read32_same _ same).trans word⟩

private theorem clock_buffer {s t : State} (stack : t.sp = localBase s) :
    Discv5.ShellNow.ARM64.Linux.buffer t = (frame s).base := by
  simp only [Discv5.ShellNow.ARM64.Linux.buffer, stack, localBase, frame,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem clock_entry {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (pc : t.pc = clockBase s.pc)
    (stack : t.sp = localBase s) (link : clockLink s.pc (continuation t)) :
    Discv5.ShellNow.ARM64.Linux.Entry t := by
  have aligned : (continuation t).toNat % 4 = 0 ∧ t.mem.canExec (continuation t) 4 = true := by
    rcases link with first | confirm
    · rw [first]
      exact ⟨(code_at e stable 9).1, (code_at e stable 9).2.1⟩
    · rw [confirm]
      exact ⟨(code_at e stable 37).1, (code_at e stable 37).2.1⟩
  have buffer := clock_buffer stack
  have grantRead := read_permission stable (e.reads (frame s) (by simp [readableRegions]))
    (off := 0) (width := 16) (by change 16 ≤ 240; decide)
  have grantWrite := write_permission stable (e.writes (frame s) (by simp [writableRegions]))
    (off := 0) (width := 16) (by change 16 ≤ 240; decide)
  change t.mem.canRead ((frame s).base + 0#64) 16 = true at grantRead
  change t.mem.canWrite ((frame s).base + 0#64) 16 = true at grantWrite
  rw [BitVec.add_zero] at grantRead grantWrite
  refine ⟨?_, running, ?_, ?_, (by rw [stack]; exact local_aligned e), (by rw [buffer]; exact grantRead),
    (by rw [buffer]; exact grantWrite),
    ?_, ?_, aligned.1, aligned.2⟩
  · rw [pc]
    exact clock_loaded e stable
  · rw [pc]
    exact e.regions (clockCode s) (by simp [executableRegions])
  · rw [stack, localBase, BitVec.toNat_sub_of_le (by change 224 ≤ s.sp.toNat; have := e.stackRoom; omega)]
    have := e.stackRoom
    change 16 ≤ s.sp.toNat - 224
    omega
  · intro a onCode onBuffer
    rw [pc] at onCode
    rw [buffer] at onBuffer
    apply e.immutable (clockCode s) (by simp [executableRegions]) (frame s)
      (by simp [writableRegions]) a (region_of_within (e.regions (clockCode s) (by simp [executableRegions])) onCode)
    obtain ⟨i, fit, atAddr⟩ := onBuffer
    exact region_of_within (e.regions (frame s) (by simp [readableRegions])) ⟨i, by change i < 240; omega, atAddr⟩
  · intro inClock
    change Discv5.ShellSockaddr.ARM64.Within t.pc 68 (continuation t) at inClock
    rw [pc] at inClock
    obtain ⟨i, fit, address⟩ := inClock
    rcases link with first | confirm
    · rw [first, clockBase, BitVec.sub_eq_add_neg, BitVec.add_assoc] at address
      have := congrArg BitVec.toNat ((BitVec.add_right_inj s.pc).mp address)
      change 36 = (18446744073709550912 + i % 18446744073709551616) % 18446744073709551616 at this
      omega
    · rw [confirm, clockBase, BitVec.sub_eq_add_neg, BitVec.add_assoc] at address
      have := congrArg BitVec.toNat ((BitVec.add_right_inj s.pc).mp address)
      change 148 = (18446744073709550912 + i % 18446744073709551616) % 18446744073709551616 at this
      omega


theorem clock_run {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (pc : t.pc = clockBase s.pc)
    (stack : t.sp = localBase s) (link : clockLink s.pc (continuation t))
    (c : Discv5.ShellNow.ARM64.Linux.Completion) :
    ∃ (u : State) (trace : List Discv5.ShellNow.ARM64.Linux.Observation), Replay s t (trace.map Observation.clock) [.clock c] u ∧
      trace.length ≤ 17 ∧ Discv5.ShellNow.ARM64.Linux.ABI t u ∧
      u.readReg64 .x0 = Discv5.ShellNow.reference c.reply ∧
      (∀ a, ¬ Discv5.ShellSockaddr.ARM64.Within (frame s).base 16 a → u.mem.cells a = t.mem.cells a) := by
  have checked := clock_entry e stable running pc stack link
  obtain ⟨u, trace, run, bound, _⟩ := ARM64.Linux.discv5_shell_now.equal.termination c t checked
  have returns := ARM64.Linux.discv5_shell_now.equal.abi c t u trace checked run
  have value := ARM64.Linux.discv5_shell_now.equal.reference c t u trace checked run
  have frameCells := (ARM64.Linux.discv5_shell_now.equal.memorySafety c t u trace checked run).2
  rw [clock_buffer stack] at frameCells
  have live : t.pc ≠ continuation s := by
    intro returned
    apply e.returnOutside (clockCode s) (by simp [executableRegions])
    rw [← returned, pc]
    have first := Discv5.Bucket.ARM64.offset_in
      (e.regions (clockCode s) (by simp [executableRegions])) (i := 0) (by change 0 < 68; decide)
    change (clockCode s).Contains (clockBase s.pc + 0#64) at first
    rwa [BitVec.add_zero] at first
  exact ⟨u, trace, by simpa using Replay.clock c pc live link stack checked run (.done u),
    bound, returns, value, frameCells⟩


private theorem clock_readable (c : Discv5.ShellNow.ARM64.Linux.Completion) (m : Memory)
    (addr a : Address) (n : Nat) (grant : m.canRead a n = true) :
    (c.memory m addr).canRead a n = true := by
  cases reply : c.reply with
  | time sample =>
    rw [Discv5.ShellNow.ARM64.Linux.Completion.memory, reply]
    exact word_readable _ _ _ _ _ (word_readable _ _ _ _ _ grant)
  | error errno positive bounded =>
    rw [Discv5.ShellNow.ARM64.Linux.Completion.memory, reply]
    generalize c.partialWrites = writes
    induction writes generalizing m with
    | nil => exact grant
    | cons next rest ih =>
      apply ih
      exact Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ grant

theorem clock_frame {table socket deadline s t u} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (pc : t.pc = clockBase s.pc)
    (stack : t.sp = localBase s) (link : clockLink s.pc (continuation t))
    {c : Discv5.ShellNow.ARM64.Linux.Completion} {trace}
    (run : Discv5.ShellNow.ARM64.Linux.Returned t.pc (continuation t) c t trace u) :
    Frame s u := by
  have checked := clock_entry e stable running pc stack link
  obtain ⟨v, path, _, _, unique⟩ := ARM64.Linux.discv5_shell_now.equal.termination c t checked
  have canonical := Discv5.ShellNow.ARM64.Linux.execute c checked
  have result := (unique _ _ run).1.trans (unique _ _ canonical).1.symm
  rw [result]
  have frameClock := Discv5.ShellNow.ARM64.Linux.terminal_frame c t
  rw [clock_buffer stack] at frameClock
  refine stable.trans ?_ frameClock.2 ?_
  · intro a outside
    apply frameClock.1
    intro hit
    apply outside
    refine ⟨frame s, by simp [writableRegions], ?_⟩
    obtain ⟨i, fit, loc⟩ := hit
    exact region_of_within (e.regions (frame s) (by simp [readableRegions]))
      ⟨i, by change i < 240; omega, loc⟩
  · intro a n grant
    have memory : (Discv5.ShellNow.ARM64.Linux.terminal c t).mem =
        c.memory t.mem (Discv5.ShellNow.ARM64.Linux.buffer t) := by
      unfold Discv5.ShellNow.ARM64.Linux.terminal
      split <;> rfl
    rw [memory]
    exact clock_readable c _ _ _ _ grant


theorem first_clock {table socket deadline s} (e : Entry table socket deadline s)
    (c : Discv5.ShellNow.ARM64.Linux.Completion) :
    ∃ trace, Replay s s trace [.clock c]
        (Discv5.ShellNow.ARM64.Linux.terminal c (initialClockEntry s)) ∧ trace.length ≤ 26 ∧
      Frame s (Discv5.ShellNow.ARM64.Linux.terminal c (initialClockEntry s)) ∧
      Discv5.ShellNow.ARM64.Linux.ABI (initialClockEntry s)
        (Discv5.ShellNow.ARM64.Linux.terminal c (initialClockEntry s)) ∧
      (Discv5.ShellNow.ARM64.Linux.terminal c (initialClockEntry s)).readReg64 .x0 =
        Discv5.ShellNow.reference c.reply := by
  let t := initialClockEntry s
  have stable : Frame s t := pushed_frame e (by rw [Discv5.Bucket.ARM64.saved_length]; decide) rfl
  have running : t.status = .Running := e.running
  have pc : t.pc = clockBase s.pc := rfl
  have stack : t.sp = localBase s := rfl
  have link : clockLink s.pc (continuation t) := .inl rfl
  have checked := clock_entry e stable running pc stack link
  obtain ⟨a, prefixRun, aLen⟩ := parked_entry e
  obtain ⟨b, branch, bLen⟩ := before_clock e
  obtain ⟨v, path, _, bound, unique⟩ := ARM64.Linux.discv5_shell_now.equal.termination c t checked
  have child := Discv5.ShellNow.ARM64.Linux.execute c checked
  have canonical := unique _ _ child
  have childBound : (Discv5.ShellNow.ARM64.Linux.trace c t).length ≤ 17 := by
    rw [canonical.2]
    exact bound
  have live : t.pc ≠ continuation s := by
    intro atReturn
    apply e.returnOutside (clockCode s) (by simp [executableRegions])
    rw [← atReturn, pc]
    have first := Discv5.Bucket.ARM64.offset_in
      (e.regions (clockCode s) (by simp [executableRegions])) (i := 0) (by change 0 < 68; decide)
    change (clockCode s).Contains (clockBase s.pc + 0#64) at first
    rwa [BitVec.add_zero] at first
  have call := Replay.clock (owner := s) c pc live link stack checked child (.done _)
  refine ⟨_, (prefixRun.append branch).append call, ?_,
    clock_frame e stable running pc stack link child,
    ARM64.Linux.discv5_shell_now.equal.abi c t _ _ checked child,
    ARM64.Linux.discv5_shell_now.equal.reference c t _ _ checked child⟩
  simp only [List.length_append, List.length_map, List.length_nil, Nat.add_zero, aLen, bLen]
  omega

end Discv5.ShellReceive.ARM64.Linux
