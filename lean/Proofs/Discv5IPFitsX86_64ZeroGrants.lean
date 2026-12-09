import Proofs.Discv5IPFitsX86_64LoopStartGrants
import Proofs.Discv5IPFitsX86_64Zero

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500

theorem Replay.same_length {base stop : Val} {start first second : Cpu} {xs ys : List Access}
    (a : Replay base stop start xs first) (b : Replay base stop start ys second)
    (length : xs.length = ys.length) : first = second ∧ xs = ys := by
  induction a generalizing second ys with
  | done =>
    cases b with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ _ _ => simp at length
  | next live away fetched rest ih =>
    cases b with
    | done => simp at length
    | next _ _ found tail =>
      cases Option.some.inj (fetched.symm.trans found)
      simp only [List.length_cons, Nat.succ.injEq] at length
      obtain ⟨rfl, rfl⟩ := ih tail length
      exact ⟨rfl, rfl⟩

theorem initialize_counts_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 30 s) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 32 t ∧ t.regs = s.regs ∧
      t.mem.readSize .q (scratchWord initial 0) = 0 ∧
      t.mem.readSize .q (scratchWord initial 8) = 0 ∧
      t.mem.readSize .q (scratchWord initial 16) = s.mem.readSize .q (scratchWord initial 16) ∧
      t.mem.readSize .q (scratchWord initial 24) = s.mem.readSize .q (scratchWord initial 24) ∧
      t.flags.df = s.flags.df ∧ trace.length = 2 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨t, trace, run, c32, regs, table, bucket, same16, same24, df, length⟩ := initialize_counts entry cursor
  obtain ⟨first, c31⟩ := store_zero (j := 31) entry cursor 0 8 rfl rfl (by decide)
  obtain ⟨second, _⟩ := store_zero (j := 32) entry c31 8 9 rfl rfl (by decide)
  let events : List Access := [⟨sitePC initial.rip 30, 8, none, some (scratchWord initial 0, 8)⟩,
    ⟨sitePC initial.rip 31, 9, none, some (scratchWord initial 8, 8)⟩]
  have candidate : Replay initial.rip (returnPC initial) s events _ := first.append second
  have same := run.same_length candidate (by simpa [events] using length)
  have traceEq : trace = events := same.2
  refine ⟨t, trace, run, c32, regs, table, bucket, same16, same24, df, length, ?_⟩
  rw [traceEq]
  intro event member
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · refine ⟨caller_code_grant entry 30, ?_, ?_⟩
    · simp
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply write_grant entry
      intro j fit
      exact workInside (workWord (off := 0) entry (by decide) j fit)
  · refine ⟨caller_code_grant entry 31, ?_, ?_⟩
    · simp
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply write_grant entry
      intro j fit
      exact workInside (workWord (off := 8) entry (by decide) j fit)


theorem begin_scan_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 22 s) (args : Arguments initial s) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 32 t ∧
      ScanStart initial t ∧ t.flags.df = s.flags.df ∧ trace.length ≤ 10 ∧
      ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨u, first, setup, c30, argsU, pointer, count, bits, dfU, bound, firstGrant⟩ :=
    prepare_scan_granted entry cursor args
  obtain ⟨t, second, zeroed, c32, regs, table, bucket, same16, same24, dfT, length, secondGrant⟩ :=
    initialize_counts_granted entry c30
  have argsT : Arguments initial t := by
    exact ⟨(congrArg (fun r : Regs => r.rbx) regs).trans argsU.candidate,
      (congrArg (fun r : Regs => r.rbp) regs).trans argsU.bucket,
      (congrArg (fun r : Regs => r.r12) regs).trans argsU.exclude, same24.trans argsU.state⟩
  refine ⟨t, _, setup.append zeroed, c32, ⟨argsT, ?_, ?_, ?_, table, bucket⟩, dfT.trans dfU, ?_, ?_⟩
  · exact (congrArg (fun r : Regs => r.r13) regs).trans pointer
  · exact (congrArg (fun r : Regs => r.r14) regs).trans count
  · exact (congrArg BitVec.toNat same16).trans bits
  · simp only [List.length_append, length]
    omega
  · intro event member
    rcases List.mem_append.mp member with left | right
    · exact firstGrant event left
    · exact secondGrant event right

end Discv5.IPFits.X86_64
