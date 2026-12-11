import Proofs.Discv5ShellReceiveX86_64LinuxPublicNative

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

private theorem erase_link {g table socket deadline} {initial s : Cpu} {h : Val → Bool} {m : Mem}
    (e : Entry g table socket deadline initial) (vis : Visible h initial)
    (same : eraseMemory h m = eraseMemory h s.mem)
    (stack : s.regs.rsp = initial.regs.rsp - 224) :
    m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply eraseMemory_readN _ _ _ same
  intro i fit
  apply vis _ (.inr (.inl ?_))
  rw [stack]
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    stack_span e (width := 224) (off := 0) (i := i) (by decide) (by change i < 8 at fit; omega)

private theorem erase_pollCall {h : Val → Bool} {s : Cpu} {m : Mem}
    (same : eraseMemory h m = eraseMemory h s.mem)
    (fd : ∀ i < 4, h (s.regs.rdi + BitVec.ofNat 64 i) = false)
    (events : ∀ i < 2, h (s.regs.rdi + 4 + BitVec.ofNat 64 i) = false)
    (sec : s.regs.rdx ≠ 0 → ∀ i < 8, h (s.regs.rdx + BitVec.ofNat 64 i) = false)
    (ns : s.regs.rdx ≠ 0 → ∀ i < 8, h (s.regs.rdx + 8 + BitVec.ofNat 64 i) = false) :
    pollCall {s with mem := m} = pollCall s := by
  unfold pollCall
  dsimp only
  have f := eraseMemory_readN h m s.mem same _ _ fd
  have k := eraseMemory_readN h m s.mem same _ _ events
  simp only [Mem.readSize, Size.bytes, f, k]
  split
  · rfl
  · rename_i nonnull
    rw [eraseMemory_readN h m s.mem same _ _ (sec nonnull),
      eraseMemory_readN h m s.mem same _ _ (ns nonnull)]

private theorem erase_recvCall {h : Val → Bool} {s : Cpu} {m : Mem}
    (same : eraseMemory h m = eraseMemory h s.mem)
    (sender : ∀ i < 4, h (s.regs.r9 + BitVec.ofNat 64 i) = false) :
    recvCall {s with mem := m} = recvCall s := by
  unfold recvCall
  dsimp only
  simp only [Mem.readSize, Size.bytes, eraseMemory_readN h m s.mem same _ _ sender]

theorem Replay.erase_run {g table socket deadline initial start final h trace effects alternate}
    (e : Entry g table socket deadline initial)
    (vis : Visible h initial) (hidden : HidesOutput h initial)
    (run : Replay initial.rip (continuation initial) initial.regs.rsp start trace effects final)
    (inside : TraceWithin initial trace) {other : Cpu}
    (same : erase h other = erase h start) (matchEffects : EffectsMatch effects alternate) :
    ∃ out, Replay initial.rip (continuation initial) initial.regs.rsp other trace alternate out ∧
      erase h out = erase h final := by
  induction run generalizing other alternate with
  | done =>
    cases matchEffects
    exact ⟨other, .done _, same⟩
  | @ordinary s t u trace effects i instr live running pc bytes decoded retired tail ih =>
    let clone : Cpu := {s with mem := other.mem}
    have changeOther : other = clone := erase_eq_nonmemory same.symm
    have ss : eraseMemory h other.mem = eraseMemory h s.mem := congrArg Cpu.mem same
    have front : (Observation.user (observe s instr)).Within initial := inside _ (by simp)
    have cover : FetchWithin initial s.rip widths[i.val]! := parent_fetch_within e pc (slot_bounds i)
    have fetched := fetch_erased ss (fun j ok => vis _ (.inl (cover j ok)))
    have meaning := decoded
    rw [bytes] at meaning
    obtain ⟨observeEq, stepEq⟩ := erase_user i s instr h other.mem ss meaning live
      (fun p n shape j ok => vis _ (.inr (front.2.reads p n shape j ok)))
    obtain ⟨out, next, eq⟩ := ih (fun obs listed => inside obs (List.mem_cons.mpr (.inr listed)))
      (stepEq.trans (congrArg (erase h) retired)) matchEffects
    refine ⟨out, ?_, eq⟩
    rw [changeOther]
    have answer := Replay.ordinary (s := clone) i instr live running pc (fetched.trans bytes)
      (fetched.symm ▸ decoded) rfl next
    rwa [show observe clone instr = _ from observeEq] at answer
  | @clock s t u trace effects clockTrace completion pc running link stack completed tail ih =>
    cases matchEffects with
    | clock _ agreement =>
      let clone : Cpu := {s with mem := other.mem}
      have changeOther : other = clone := erase_eq_nonmemory same.symm
      have ss : eraseMemory h other.mem = eraseMemory h s.mem := congrArg Cpu.mem same
      have linkEq : Discv5.ShellNow.X86_64.Linux.continuation clone =
          Discv5.ShellNow.X86_64.Linux.continuation s := erase_link e vis ss stack
      have childZone : TraceWithin initial (clockTrace.map .clock) :=
        fun obs h => inside obs (List.mem_append.mpr (.inl h))
      obtain ⟨middle, reached, eq⟩ := clock_erased_replay vis completed.1 childZone
        (other := clone) (by rw [← changeOther]; exact same)
      have completedOther : Discv5.ShellNow.X86_64.Linux.Finished completion clone middle clockTrace := by
        unfold Discv5.ShellNow.X86_64.Linux.Finished
        rw [linkEq]
        exact ⟨reached, (congrArg Cpu.rip eq).trans completed.2⟩
      obtain ⟨out, next, final⟩ := ih (fun obs h => inside obs (List.mem_append.mpr (.inr h))) eq agreement
      refine ⟨out, ?_, final⟩
      rw [changeOther]
      exact .clock completion pc running (linkEq.symm ▸ link) stack completedOther next
  | @endpoint s t u trace effects endpointTrace pc running link stack completed tail ih =>
    let clone : Cpu := {s with mem := other.mem}
    have changeOther : other = clone := erase_eq_nonmemory same.symm
    have ss : eraseMemory h other.mem = eraseMemory h s.mem := congrArg Cpu.mem same
    have linkEq : Discv5.ShellEndpoint.X86_64.continuation clone =
        Discv5.ShellEndpoint.X86_64.continuation s := erase_link e vis ss stack
    have childZone : TraceWithin initial (endpointTrace.map .endpoint) :=
      fun obs h => inside obs (List.mem_append.mpr (.inl h))
    obtain ⟨middle, reached, eq⟩ := endpoint_erased_run vis e.endpointCodeValid completed childZone
      (other := clone) (by rw [← changeOther]; exact same)
    obtain ⟨out, next, final⟩ := ih (fun obs h => inside obs (List.mem_append.mpr (.inr h))) eq matchEffects
    refine ⟨out, ?_, final⟩
    rw [changeOther]
    exact .endpoint pc running (linkEq.trans link) stack reached next
  | @poll s u trace effects completion live running pc bytes number tail ih =>
    cases matchEffects with
    | poll _ _ agreement =>
      let clone : Cpu := {s with mem := other.mem}
      have changeOther : other = clone := erase_eq_nonmemory same.symm
      have ss : eraseMemory h other.mem = eraseMemory h s.mem := congrArg Cpu.mem same
      have front : (Observation.poll s.rip (pollCall s)).Within initial := inside _ (by simp)
      have call := erase_pollCall ss (fun i fit => vis _ (.inr (front.2.1 i fit)))
        (fun i fit => vis _ (.inr (front.2.2.1 i fit)))
        (fun nz i fit => vis _ (.inr ((front.2.2.2.2 nz).1 i fit)))
        (fun nz i fit => vis _ (.inr ((front.2.2.2.2 nz).2.1 i fit)))
      have fetched := fetch_erased ss (fun i fit => vis _ (.inl (front.1 i fit)))
      obtain ⟨out, next, eq⟩ := ih (fun obs listed => inside obs (List.mem_cons.mpr (.inr listed)))
        (poll_complete_erased ss completion) agreement
      refine ⟨out, ?_, eq⟩
      rw [changeOther]
      have answer := Replay.poll (s := clone) completion live running pc (fetched.trans bytes) number next
      rwa [show pollCall clone = _ from call] at answer
  | @recv s u trace effects completion live running pc bytes number tail ih =>
    cases matchEffects with
    | @receive _ _ _ alternateCompletion _ metadata agreement =>
      let clone : Cpu := {s with mem := other.mem}
      have changeOther : other = clone := erase_eq_nonmemory same.symm
      have ss : eraseMemory h other.mem = eraseMemory h s.mem := congrArg Cpu.mem same
      have front : (Observation.recv s.rip (recvCall s)).Within initial := inside _ (by simp)
      have call := erase_recvCall ss (fun i fit => vis _ (.inr (front.2.2.2.1 i fit)))
      have fetched := fetch_erased ss (fun i fit => vis _ (.inl (front.1 i fit)))
      obtain ⟨out, next, eq⟩ := ih (fun obs listed => inside obs (List.mem_cons.mpr (.inr listed)))
        (recv_complete_erased ss metadata (fun i fit => hidden _ (front.2.1 i fit))) agreement
      refine ⟨out, ?_, eq⟩
      rw [changeOther]
      have answer := Replay.recv (s := clone) alternateCompletion live running pc (fetched.trans bytes) number next
      rwa [show recvCall clone = _ from call] at answer

end Discv5.ShellReceive.X86_64.Linux
