import Proofs.Discv5ShellReceiveX86_64LinuxPublicChild

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def Visible (h : Val → Bool) (initial : Cpu) : Prop :=
  ∀ a, Code initial a ∨ Reads initial a → h a = false

private theorem same_read {h : Val → Bool} {m n : Mem} (same : eraseMemory h m = eraseMemory h n)
    {a : Val} (visible : h a = false) : m.read a = n.read a := by
  rw [← eraseMemory_read h m _ visible, ← eraseMemory_read h n _ visible, same]

theorem fetch_erased {h : Val → Bool} {s : Cpu} {m : Mem} {width : Nat}
    (same : eraseMemory h m = eraseMemory h s.mem)
    (visible : ∀ i < width, h (s.rip + BitVec.ofNat 64 i) = false) :
    fetch {s with mem := m} width = fetch s width := by
  unfold fetch
  apply List.map_congr_left
  intro i occurrence
  exact congrArg UInt8.ofBitVec (same_read same (visible i (List.mem_range.mp occurrence)))

private theorem clock_fetch_erased {h : Val → Bool} {s : Cpu} {m : Mem} {width : Nat}
    (same : eraseMemory h m = eraseMemory h s.mem)
    (visible : ∀ i < width, h (s.rip + BitVec.ofNat 64 i) = false) :
    Discv5.ShellNow.X86_64.Linux.fetch {s with mem := m} width =
      Discv5.ShellNow.X86_64.Linux.fetch s width := by
  unfold Discv5.ShellNow.X86_64.Linux.fetch
  apply List.map_congr_left
  intro i occurrence
  exact congrArg (fun b : BitVec 8 => UInt8.ofNat b.toNat)
    (same_read same (visible i (List.mem_range.mp occurrence)))

private theorem endpoint_fetch_erased {h : Val → Bool} {initial s : Cpu} {m : Mem}
    (same : eraseMemory h m = eraseMemory h s.mem) (visible : Visible h initial)
    (valid : (endpointText initial.rip).Valid) :
    Discv5.ShellEndpoint.X86_64.fetch .linux (endpointBase initial.rip) {s with mem := m} =
      Discv5.ShellEndpoint.X86_64.fetch .linux (endpointBase initial.rip) s := by
  have placed : Discv5.ShellEndpoint.X86_64.memoryImage .linux (endpointBase initial.rip) m =
      Discv5.ShellEndpoint.X86_64.memoryImage .linux (endpointBase initial.rip) s.mem := by
    unfold Discv5.ShellEndpoint.X86_64.memoryImage
    apply List.map_congr_left
    intro i occurrence
    apply congrArg UInt8.ofBitVec
    apply same_read same
    apply visible _ (.inl (.inr (.inr ?_)))
    exact Discv5.Bucket.X86_64.offset_in valid (List.mem_range.mp occurrence)
  unfold Discv5.ShellEndpoint.X86_64.fetch
  dsimp only
  rw [placed]

theorem endpoint_erased_run {h : Val → Bool} {initial s t : Cpu} {stop : Val} {trace}
    (visible : Visible h initial) (valid : (endpointText initial.rip).Valid)
    (run : Discv5.ShellEndpoint.X86_64.Completed .linux (endpointBase initial.rip) stop s trace t)
    (inside : TraceWithin initial (trace.map .endpoint)) {other : Cpu}
    (same : erase h other = erase h s) :
    ∃ out, Discv5.ShellEndpoint.X86_64.Completed .linux (endpointBase initial.rip) stop other trace out ∧
      erase h out = erase h t := by
  induction run generalizing other with
  | returned atReturn =>
    have clone := erase_eq_nonmemory same.symm
    exact ⟨other, .returned (by rw [clone]; exact atReturn), same⟩
  | @next s final instr tail live away fetched suffix ih =>
    let clone : Cpu := {s with mem := other.mem}
    have changeOther : other = clone := erase_eq_nonmemory same.symm
    have ss : eraseMemory h other.mem = eraseMemory h s.mem := congrArg Cpu.mem same
    have front : (Observation.endpoint (Discv5.ShellEndpoint.X86_64.observe s instr)).Within initial :=
      inside _ (by simp)
    have rd : ReadVisible h (Discv5.ShellEndpoint.X86_64.observe s instr) :=
      fun p n r j fit => visible _ (.inr (front.2.reads p n r j fit))
    have nextFound : Discv5.ShellEndpoint.X86_64.fetch .linux (endpointBase initial.rip) clone = some instr :=
      (endpoint_fetch_erased ss visible valid).trans fetched
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obsEq, stepEq⟩ := erase_endpoint_instruction s instr h other.mem ss _ fetched live rd
      obtain ⟨out, pending, eq⟩ := ih (fun obs listed => inside obs
        (by simp only [List.map_cons, List.mem_cons]; exact .inr listed)) stepEq
      refine ⟨out, ?_, eq⟩
      rw [changeOther]
      have execution := Discv5.ShellEndpoint.X86_64.Completed.next (s := clone) live away nextFound pending
      rwa [show Discv5.ShellEndpoint.X86_64.observe clone instr = _ from obsEq] at execution
    · cases fetched

theorem eraseMemory_fold {α : Type} (hidden : Val → Bool)
    (writes : List α) (address : α → Val) (byte : α → BitVec 8) {m n : Mem}
    (same : eraseMemory hidden m = eraseMemory hidden n) :
    eraseMemory hidden (writes.foldl (fun data el => data.write (address el) (byte el)) m) =
      eraseMemory hidden (writes.foldl (fun data el => data.write (address el) (byte el)) n) := by
  induction writes generalizing m n with
  | nil => exact same
  | cons el rest ih => exact ih (eraseMemory_write hidden _ _ same (address el) (byte el))

theorem clock_complete_erased (hidden : Val → Bool) (s : Cpu) (m : Mem)
    (same : eraseMemory hidden m = eraseMemory hidden s.mem)
    (c : Discv5.ShellNow.X86_64.Linux.ClockCompletion) :
    erase hidden (Discv5.ShellNow.X86_64.Linux.completeClock c {s with mem := m}) =
      erase hidden (Discv5.ShellNow.X86_64.Linux.completeClock c s) := by
  have uses : eraseMemory hidden (c.writeMemory s.regs.rsi m) =
      eraseMemory hidden (c.writeMemory s.regs.rsi s.mem) := by
    cases c with
    | sample value saved =>
      simp only [Discv5.ShellNow.X86_64.Linux.ClockCompletion.writeMemory, Mem.writeSize, Size.bytes]
      have low := eraseMemory_writeN hidden m s.mem same s.regs.rsi value.seconds 8
      exact eraseMemory_writeN hidden _ _ low (s.regs.rsi + 8) value.nanoseconds 8
    | error errno pos bound writes saved =>
      simp only [Discv5.ShellNow.X86_64.Linux.ClockCompletion.writeMemory]
      exact eraseMemory_fold hidden writes (fun el => s.regs.rsi + BitVec.ofNat 64 el.1.val) Prod.snd same
  unfold erase Discv5.ShellNow.X86_64.Linux.completeClock
  let returned : Cpu := Discv5.ShellNow.X86_64.Linux.completeClock c s
  change {returned with mem := eraseMemory hidden (c.writeMemory s.regs.rsi m)} =
    {returned with mem := eraseMemory hidden (c.writeMemory s.regs.rsi s.mem)}
  rw [uses]

theorem clock_erased_replay {h : Val → Bool} {initial s t : Cpu} {base stack stop : Val} {trace}
    {c : Discv5.ShellNow.X86_64.Linux.ClockCompletion}
    (visible : Visible h initial)
    (run : Discv5.ShellNow.X86_64.Linux.Replay c base stack stop s trace t)
    (inside : TraceWithin initial (trace.map .clock)) {other : Cpu}
    (same : erase h other = erase h s) :
    ∃ out, Discv5.ShellNow.X86_64.Linux.Replay c base stack stop other trace out ∧
      erase h out = erase h t := by
  induction run generalizing other with
  | done => exact ⟨other, .done _, same⟩
  | @ordinary s next final tailTrace i instr live running pc guard bytes decode stepEq tail ih =>
    let clone : Cpu := {s with mem := other.mem}
    have changeOther : other = clone := erase_eq_nonmemory same.symm
    have ss : eraseMemory h other.mem = eraseMemory h s.mem := congrArg Cpu.mem same
    have evt : (Observation.clock (Discv5.ShellNow.X86_64.Linux.userEvent s i)).Within initial :=
      inside _ (by simp)
    have fetched := clock_fetch_erased ss (fun j ok => visible _ (.inl (evt.1 j ok)))
    have actual := decode
    rw [bytes, Discv5.ShellNow.X86_64.Linux.image_decode] at actual
    have meaning : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr := Option.some.inj actual
    obtain ⟨obsEq, retired⟩ := erase_clock_user i s instr h other.mem ss meaning live
      (fun p n shape j ok => visible _ (.inr (evt.2.1 p n shape j ok)))
    have advanced : erase h (step instr clone) = erase h next := retired.trans (congrArg (erase h) stepEq)
    obtain ⟨out, remaining, eq⟩ := ih (fun obs listed => inside obs
      (by simp only [List.map_cons, List.mem_cons]; exact .inr listed)) advanced
    refine ⟨out, ?_, eq⟩
    rw [changeOther]
    have answer := Discv5.ShellNow.X86_64.Linux.Replay.ordinary (s := clone) i instr live
      running pc guard (fetched.trans bytes) (fetched.symm ▸ decode) rfl remaining
    rwa [show Discv5.ShellNow.X86_64.Linux.userEvent clone i = _ from obsEq] at answer
  | @clock s final tailTrace live running pc bytes decoded number clockId buffer tail ih =>
    let clone : Cpu := {s with mem := other.mem}
    have changeOther : other = clone := erase_eq_nonmemory same.symm
    have ss : eraseMemory h other.mem = eraseMemory h s.mem := congrArg Cpu.mem same
    have evt : (Observation.clock (Discv5.ShellNow.X86_64.Linux.clockEvent s c)).Within initial :=
      inside _ (by simp)
    have fetched := clock_fetch_erased ss (fun j ok => visible _ (.inl (evt.1 j ok)))
    obtain ⟨out, remaining, eq⟩ := ih (fun obs listed => inside obs
      (by simp only [List.map_cons, List.mem_cons]; exact .inr listed))
      (clock_complete_erased h s other.mem ss c)
    refine ⟨out, ?_, eq⟩
    rw [changeOther]
    exact Discv5.ShellNow.X86_64.Linux.Replay.clock (s := clone) live running pc
      (fetched.trans bytes) (fetched.symm ▸ decoded) number clockId buffer remaining

end Discv5.ShellReceive.X86_64.Linux
