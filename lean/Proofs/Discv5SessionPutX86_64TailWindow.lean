import Proofs.Discv5SessionPutX86_64CopiesWindow
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem tail_trace_pc (base dst key1 key2 context : Address) :
    ∀ e ∈ tailPublicTrace base dst key1 key2 context, ParentSafePC base e := by
  intro e member
  simp only [tailPublicTrace, fourKeyTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;>
    simpa [ParentSafePC] using parent_safe_site base _ (by decide) (by decide)

theorem tail_trace_stationary (base dst key1 key2 context high : Address)
    (reads : ∀ p ∈ [key1, key1 + 8#64, key2, key2 + 8#64, context + 24#64], p ≠ high)
    (writes : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], dst + off ≠ high - 8#64) :
    ∀ e ∈ tailPublicTrace base dst key1 key2 context, StackStationaryEvent high e := by
  have r0 := reads key1 (by simp)
  have r1 := reads (key1 + 8#64) (by simp)
  have r2 := reads key2 (by simp)
  have r3 := reads (key2 + 8#64) (by simp)
  have r4 := reads (context + 24#64) (by simp)
  have w0 := writes 64 (by simp)
  have w1 := writes 72 (by simp)
  have w2 := writes 80 (by simp)
  have w3 := writes 88 (by simp)
  have w4 := writes 96 (by simp)
  have w5 := writes 104 (by simp)
  intro e member
  simp only [tailPublicTrace, fourKeyTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;>
    simp [StackStationaryEvent, *]

theorem tail_original_stationary {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s w : Cpu}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s)
    (selected : w.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress s)
    (key1 : w.regs.r12 = s.regs.rcx) (key2 : w.regs.r13 = s.regs.r8)
    (context : w.regs.r15 = s.regs.rdi) :
    ∀ e ∈ tailPublicTrace s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15,
      StackStationaryEvent (Discv5.Bucket.X86_64.spillAddress s 7) e := by
  let high := Discv5.Bucket.X86_64.spillAddress s 7
  let low := Discv5.Bucket.X86_64.spillAddress s 8
  have highIn : (Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains high := by
    simpa [high] using private_stack_spill s entry.lower 6 0 (by decide) (by decide)
  have lowIn : (Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains low := by
    simpa [low] using private_stack_spill s entry.lower 7 0 (by decide) (by decide)
  have lowEq : high - 8#64 = low := by
    simp [high, low, Discv5.Bucket.X86_64.spillAddress, BitVec.sub_sub]
  have p := expected_termination entry.termination
  have valid := (selected_address_bounds s p.stage.tableNonzero p.stage.tableValid).2
  have caller := expected_regions entry.caller
  apply tail_trace_stationary
  · intro q listed equal
    rw [key1, key2, context] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl
    · apply caller.keyStack s.regs.rcx (by simp) 0 (by decide)
      simpa [equal] using highIn
    · apply caller.keyStack (s.regs.rcx + 8#64) (by simp) 0 (by decide)
      simpa [equal] using highIn
    · apply caller.keyStack s.regs.r8 (by simp) 0 (by decide)
      simpa [equal] using highIn
    · apply caller.keyStack (s.regs.r8 + 8#64) (by simp) 0 (by decide)
      simpa [equal] using highIn
    · apply caller.clockStack 0 (by decide)
      simpa [equal] using highIn
  · intro off listed equal
    have inOutput := tail_byte_in_output s valid off listed 0 (by decide)
    have equal2 : Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off = low := by
      simpa [selected, high, lowEq] using equal
    apply caller.stackOutput low lowIn
    simpa [equal2] using inOutput
end Discv5.SessionPut.X86_64
