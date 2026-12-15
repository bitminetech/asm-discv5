import Proofs.Discv5ShellReceiveMacOSX86EntryRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellNow.X86_64.MacOS (Grants Completion Replay Granted Entry Preserved Frame frame)
open Discv5.Bucket.X86_64 (call_effect)

open Discv5.ShellReceive.MacOSWait (plan)
open Discv5.ShellReceive.MacOSAbsoluteClock (residue modulus)

def deadlineValue (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi

structure Context (s : Cpu) (exports : String → Val) (t : Cpu) : Prop where
  live : t.ms = none
  forward : t.flags.df = false
  stable : Stable s exports t.mem
  stack : t.regs.rsp = s.regs.rsp - 264
  socket : t.regs.rbx = s.regs.rdi
  event : t.regs.r12 = s.regs.rdx
  descriptor : t.mem.readSize .q t.regs.rbx = s.mem.readSize .q s.regs.rdi

structure ClockResult (s : Cpu) (exports : String → Val) (c : Discv5.ShellNow.X86_64.MacOS.Completion) (t : Cpu) : Prop
    extends Context s exports t where
  unchanged : ∀ p : Val, Unmodified s p → t.mem.readSize .q p = s.mem.readSize .q p
  next : t.rip = pcAt s.rip 11
  argument : t.regs.rbp = s.regs.rsi
  deadline : t.mem.readSize .q t.regs.rbp = deadlineValue s
  sample : t.regs.rax = c.value / 1000000
  decision : deadlinePlan t.regs.rax (deadlineValue s) =
    plan intelScale (deadlineValue s).toNat (intelScale.sample c.value.toNat) c.value.toNat

theorem clock_sample (v : Val) : (v / 1000000).toNat = intelScale.sample v.toNat := by
  have small : v.toNat < modulus := v.isLt
  rw [BitVec.toNat_udiv]
  simp only [MacOSWait.Scale.sample, intelScale, residue, Nat.mul_one, Nat.one_mul,
    Nat.mod_eq_of_lt small]
  rfl

theorem clock_run {s : Cpu} {exports : String → Val}
    (loans : EntryLoans s exports) (api : Val) (g : Grants) (c : Discv5.ShellNow.X86_64.MacOS.Completion)
    (grant : Entry g api (clockChild s)) :
    ∃ front body t, Segment s.rip (continuation s) s front (clockChild s) ∧
      front.length = 11 ∧ Replay api (LocalCall.link s.rip .now) c (clockChild s) body t ∧
      (∀ obs ∈ body, Granted g api (clockChild s) obs) ∧ body.length ≤ 9 ∧
      ClockResult s exports c t := by
  obtain ⟨trace, len, first, saved, pc⟩ := prologue_segment loans
  obtain ⟨t, body, call, invoked, allowed, steps, _, next, sp, value, memory, abi⟩ :=
    Now.actual_call s.rip (continuation s) api (prologue s) g c pc loans.live
      (pc ▸ loans.outside _) loans.target saved.image grant
  obtain ⟨stable, same⟩ := clock_frame loans memory
  obtain ⟨_, _, fd, arg, event, df⟩ := clock_link loans
  have rb : t.regs.rbx = s.regs.rdi := (abi.2.2.2.1 .rbx (by simp)).trans fd
  have bp : t.regs.rbp = s.regs.rsi := (abi.2.2.2.1 .rbp (by simp)).trans arg
  have keep : Context s exports t :=
    ⟨abi.1, abi.2.2.2.2.1.trans df, stable, sp, rb, (abi.2.2.2.1 .r12 (by simp)).trans event,
      by rw [rb]; exact same _ loans.socket⟩
  refine ⟨_, body, t, first.append call, ?_, invoked, allowed, steps, keep, same, next, bp, ?_, value, ?_⟩
  · rw [List.length_append, len]; rfl
  · rw [bp]; exact same _ loans.deadline
  · apply deadline_plan
    rw [value]
    exact clock_sample _

end Discv5.ShellReceive.MacOS.X86_64
