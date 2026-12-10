import Proofs.Discv5SessionPutX86_64FindStackPrefix
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less)
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem setup_prefix_stack {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s u : Cpu} {before : List Access}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s)
    (segment : Replay s.rip stop s before u) (short : before.length ≤ 13) :
    s.regs.rsp.toNat - 128 ≤ u.regs.rsp.toNat ∧ u.regs.rsp.toNat ≤ s.regs.rsp.toNat := by
  have p := expected_stage entry.termination.stage
  have lower := entry.lower
  by_cases early : before.length ≤ 6
  · have h := prologue_prefix_stack entry segment early
    rw [h]; omega
  let s6 := afterPush s 6
  let s7 : Cpu := {s6 with
    regs := s6.regs.set .rsp (s6.regs.rsp - 8#64)
    flags := Flags.sub .q s6.regs.rsp 8#64 s6.flags
    rip := sitePC s.rip (7 : Site)}
  let s8 : Cpu := {s7 with regs := s7.regs.set .r15 (s7.regs.get .rdi), rip := sitePC s.rip (8 : Site)}
  let s9 : Cpu := {s8 with regs := s8.regs.set .rbx (s8.regs.get .rsi), rip := sitePC s.rip (9 : Site)}
  let s10 : Cpu := {s9 with regs := s9.regs.set .rbp (s9.regs.get .rdx), rip := sitePC s.rip (10 : Site)}
  let s11 : Cpu := {s10 with regs := s10.regs.set .r12 (s10.regs.get .rcx), rip := sitePC s.rip (11 : Site)}
  let s12 : Cpu := {s11 with regs := s11.regs.set .r13 (s11.regs.get .r8), rip := sitePC s.rip (12 : Site)}
  have loaded (j : Nat) (hj : j < 6) := afterPush_image s j (by omega) p.loaded p.pushApart
  have away (j : Nat) (hj : j < 6) : (afterPush s j).rip ≠ stop := p.code.away ⟨j, by omega⟩
  have p6 := pushes p.live 6 (by omega) loaded away
  have cursor : Cursor s.rip (6 : Site) s6 := ⟨rfl, p.live, afterPush_image s 6 (by omega) p.loaded p.pushApart⟩
  have h0 := subtract_stack_at cursor (by rw [cursor.here]; exact p.code.away 6)
  change Replay s.rip stop s6 _ s7 ∧ Cursor s.rip 7 s7 at h0
  have h1 := move_at (j := 8) h0.2 (by rw [h0.2.here]; exact p.code.away 7) .r15 .rdi 3 (by decide +kernel) (by decide +kernel)
  change Replay s.rip stop s7 _ s8 ∧ Cursor s.rip 8 s8 at h1
  have h2 := move_at (j := 9) h1.2 (by rw [h1.2.here]; exact p.code.away 8) .rbx .rsi 3 (by decide +kernel) (by decide +kernel)
  change Replay s.rip stop s8 _ s9 ∧ Cursor s.rip 9 s9 at h2
  have h3 := move_at (j := 10) h2.2 (by rw [h2.2.here]; exact p.code.away 9) .rbp .rdx 3 (by decide +kernel) (by decide +kernel)
  change Replay s.rip stop s9 _ s10 ∧ Cursor s.rip 10 s10 at h3
  have h4 := move_at (j := 11) h3.2 (by rw [h3.2.here]; exact p.code.away 10) .r12 .rcx 3 (by decide +kernel) (by decide +kernel)
  change Replay s.rip stop s10 _ s11 ∧ Cursor s.rip 11 s11 at h4
  have h5 := move_at (j := 12) h4.2 (by rw [h4.2.here]; exact p.code.away 11) .r13 .r8 3 (by decide +kernel) (by decide +kernel)
  change Replay s.rip stop s11 _ s12 ∧ Cursor s.rip 12 s12 at h5
  have h6 := enter_find h5.2 (by rw [h5.2.here]; exact p.code.away 12) p.findCanonical
  have hp7 := p6.append h0.1
  have hp8 := hp7.append h1.1
  have hp9 := hp8.append h2.1
  have hp10 := hp9.append h3.1
  have hp11 := hp10.append h4.1
  have hp12 := hp11.append h5.1
  have hp13 := hp12.append h6
  have size : before.length = 7 ∨ before.length = 8 ∨ before.length = 9 ∨ before.length = 10 ∨
      before.length = 11 ∨ before.length = 12 ∨ before.length = 13 := by omega
  have small : 64 ≤ s.regs.rsp.toNat := by omega
  have nat7 := spill_nat s small (n := 7) (by omega)
  have nat8 := spill_nat s small (n := 8) (by omega)
  rcases size with n | n | n | n | n | n | n
  · have same := (segment.same_length hp7 (by simp [n, prologue_trace_length])).1
    rw [same]
    simp only [s12, s11, s10, s9, s8, s7, s6, enteredFind, afterPush, Regs.set]
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length hp8 (by simp [n, prologue_trace_length])).1
    rw [same]
    simp only [s12, s11, s10, s9, s8, s7, s6, enteredFind, afterPush, Regs.set]
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length hp9 (by simp [n, prologue_trace_length])).1
    rw [same]
    simp only [s12, s11, s10, s9, s8, s7, s6, enteredFind, afterPush, Regs.set]
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length hp10 (by simp [n, prologue_trace_length])).1
    rw [same]
    simp only [s12, s11, s10, s9, s8, s7, s6, enteredFind, afterPush, Regs.set]
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length hp11 (by simp [n, prologue_trace_length])).1
    rw [same]
    simp only [s12, s11, s10, s9, s8, s7, s6, enteredFind, afterPush, Regs.set]
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length hp12 (by simp [n, prologue_trace_length])).1
    rw [same]
    simp only [s12, s11, s10, s9, s8, s7, s6, enteredFind, afterPush, Regs.set]
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length hp13 (by simp [n, prologue_trace_length])).1
    rw [same]
    simp only [s12, s11, s10, s9, s8, s7, s6, enteredFind, afterPush, Regs.set]
    rw [spill_one_less, spill_one_less, nat8]
    omega
end Discv5.SessionPut.X86_64
