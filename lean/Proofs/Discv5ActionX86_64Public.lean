import Proofs.Discv5ActionX86_64Run

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 8500
set_option maxHeartbeats 850000

theorem spilled_on_public {s u : Cpu} (code : s.rip = u.rip) (stk : s.regs.rsp = u.regs.rsp)
    (n : Nat) : spillTrace s n = spillTrace u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [spillTrace, ih, spillEvent, spillAddress, code, stk]

theorem recovered_on_public {s u : Cpu} (code : s.rip = u.rip) (stk : s.regs.rsp = u.regs.rsp)
    (n : Nat) : popTrace s n = popTrace u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [popTrace, ih, popEvent, spillAddress, code, stk]

theorem returned_rax (s u : Cpu) : (returned s u).regs.rax = u.regs.rax :=
  (restored_only_spills s.regs (gapRemoved s u).regs 6).2

theorem rejected_value (s : Cpu) : (firstBranch s).regs.rax = 0 := by
  dsimp only [firstBranch, comparison, clearedResult, arithmeticAt, registerAt, Regs.set]

theorem return_value_public {s u : Cpu} (pub : SamePublic s u) :
    (returned s (epilogueStart s)).regs.rax = (returned u (epilogueStart u)).regs.rax := by
  obtain ⟨_, _, _, _, storage, sizeBuffer, count, bytes⟩ := pub
  have room : available s = available u := by simp only [available, sizeBuffer, count]
  have outputEq : output s = output u := by simp only [output, storage, count]
  by_cases enough : size u ≤ available u
  · have enoughHere : size s ≤ available s := by rw [bytes, room]; exact enough
    rw [epilogueStart, if_pos enoughHere, epilogueStart, if_pos enough]
    rw [returned_rax, returned_rax]
    exact outputEq
  · have shortHere : ¬ size s ≤ available s := by rw [bytes, room]; exact enough
    rw [epilogueStart, if_neg shortHere, epilogueStart, if_neg enough, returned_rax, returned_rax, rejected_value, rejected_value]

theorem public_trace {s u : Cpu} (pub : SamePublic s u) : canonicalTrace s = canonicalTrace u := by
  obtain ⟨base, rsp, _, ctx, storage, cap, count, bytes⟩ := pub
  have room : available s = available u := by simp only [available, cap, count]
  have out : output s = output u := by simp only [output, storage, count]
  have baseTrace : initialTrace s = initialTrace u := by
    unfold initialTrace headerTrace capacityTrace
    rw [spilled_on_public base rsp]
    simp only [plain, sitePC, readAccess, countField, base, ctx, storage]
  have reserve : reserveTrace s = reserveTrace u := by
    simp only [reserveTrace, plain, sitePC, writeAccess, spillAddress, countField, base, storage, rsp]
  have zero : zeroTrace s = zeroTrace u := by simp only [zeroTrace, base, rsp, spillAddress, out, bytes]
  have emit : emitTrace s = emitTrace u := by simp only [emitTrace, plain, sitePC, writeAccess, base, out]
  have finish : returnTrace s = returnTrace u := by
    simp only [returnTrace, recovered_on_public base rsp, plain, readAccess, sitePC, base, rsp]
  by_cases enough : size u ≤ available u
  · have enoughHere : size s ≤ available s := by rw [bytes, room]; exact enough
    simp only [canonicalTrace, if_pos enoughHere, if_pos enough, baseTrace, reserve, zero, emit, finish]
  · have shortHere : ¬ size s ≤ available s := by rw [bytes, room]; exact enough
    simp only [canonicalTrace, if_neg shortHere, if_neg enough, baseTrace, finish]

theorem trace_bound (s : Cpu) : (canonicalTrace s).length ≤ 40 + size s := by
  by_cases enough : size s ≤ available s
  · simp only [canonicalTrace, if_pos enough, Transcript.length, Transcript.body, Transcript.child, List.length_append]
    have len : (zeroTrace s).length = size s + 5 := Discv5.Zero.X86_64.callTrace_length _ _ _ _
    rw [len]
    change 18 + 6 + (3 + 8) + (size s + 5) ≤ 40 + size s
    omega
  · simp only [canonicalTrace, if_neg enough, Transcript.length, Transcript.body, Transcript.child]
    change 26 ≤ 40 + size s
    omega

theorem returned_state_abi (s u : Cpu) (ready : ReturnReady s u) :
    (returned s u).rip = continuation s ∧ (returned s u).ms = none ∧
    (returned s u).regs.rsp = s.regs.rsp + 8#64 ∧
    ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → (returned s u).regs.get r = s.regs.get r := by
  have live : (returned s u).ms = none := (pop_state_live s u 6).trans ready.live
  refine ⟨rfl, live, rfl, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem returned_abi {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (callee : Equal Discv5.Zero.X86_64.requirements) :
    let t := returned s (epilogueStart s)
    t.rip = continuation s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r :=
  returned_state_abi s (epilogueStart s) (canonical_run callee entry).2

private def ambient (u : Cpu) := (u.flags.df, u.fsBase, u.gsBase, u.oracle.bits)

private theorem return_ambient (s u : Cpu) : ambient (returned s u) = ambient u := by
  dsimp only [ambient, returned, registerAt, popState, gapRemoved, arithmeticAt, Flags.add, Flags.fromResult]

private theorem kept_ambient (u : Cpu) : ambient (Discv5.Zero.X86_64.kept u) = ambient u := by
  dsimp only [ambient, Discv5.Zero.X86_64.kept]

private theorem emitted_ambient (s : Cpu) : ambient (emitted s) = ambient (zeroedState s) := by
  dsimp only [ambient, emitted, withKind, withSize, registerAt]

private theorem original_ambient (s : Cpu) :
    ambient (firstBranch s) = ambient s ∧ ambient (entered s) = ambient s := by
  constructor <;>
    dsimp only [ambient, entered, secondArg, firstArg, storedCount, updatedCount, reservedAddress,
      firstBranch, comparison, clearedResult, subtractedCount, subtractedHeader, readHeader, copiedArgs,
      arithmeticAt, registerAt, Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush,
      Flags.add, Flags.sub, Flags.logic, Flags.fromResult]

theorem returned_effects {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (callee : Equal Discv5.Zero.X86_64.requirements) :
    let t := returned s (epilogueStart s)
    t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.oracle.bits = s.oracle.bits := by
  have unchanged : ambient (epilogueStart s) = ambient s := by
    by_cases enough : size s ≤ available s
    · rw [epilogueStart, if_pos enough, emitted_ambient]
      have kept : Discv5.Zero.X86_64.kept (zeroedState s) = Discv5.Zero.X86_64.kept (entered s) :=
        (callee.abi g (entered s) (zeroedState s) (zeroTrace s) (zero_entry entry enough) (zero_run entry enough)).1
      have projected := (kept_ambient (zeroedState s)).symm.trans
        ((congrArg ambient kept).trans (kept_ambient (entered s)))
      exact projected.trans (original_ambient s).2
    · rw [epilogueStart, if_neg enough]
      exact (original_ambient s).1
  have same := (return_ambient s (epilogueStart s)).trans unchanged
  let v := returned s (epilogueStart s)
  change v.flags.df = s.flags.df ∧ v.fsBase = s.fsBase ∧ v.gsBase = s.gsBase ∧ v.oracle.bits = s.oracle.bits
  have dir : (ambient v).1 = (ambient s).1 := congrArg Prod.fst same
  have fs : (ambient v).2.1 = (ambient s).2.1 := congrArg (fun f => f.2.1) same
  have gs : (ambient v).2.2.1 = (ambient s).2.2.1 := congrArg (fun f => f.2.2.1) same
  have oracle : (ambient v).2.2.2 = (ambient s).2.2.2 := congrArg (fun f => f.2.2.2) same
  exact ⟨dir, fs, gs, oracle⟩

end Discv5.Action.X86_64
