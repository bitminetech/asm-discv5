import Proofs.Discv5SessionPutX86_64FrameRegions
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000

theorem Replay.finished_unique {base stop : Address} {s a b : Cpu} {xs ys : List Access}
    (first : Replay base stop s xs a) (second : Replay base stop s ys b)
    (aStop : a.rip = stop) (bStop : b.rip = stop) : a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done s =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ inside _ _ => exact False.elim (inside aStop)
  | @next s t i xs live inside fetched rest ih =>
    cases second with
    | done => exact False.elim (inside bStop)
    | @next _ b j ys live' inside' fetched' rest' =>
      have same : i = j := Option.some.inj (fetched.symm.trans fetched')
      subst j
      obtain ⟨states, traces⟩ := ih rest' aStop bStop
      exact ⟨states, congrArg (List.cons (observe s i)) traces⟩

theorem entry_slot_frame_gprs {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 64 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧ SlotEffect s t ∧ Frame s t ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.r15 = s.regs.r15 ∧ t.regs.r14 = s.regs.r14 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.rbx = s.regs.rbx ∧ t.ms = none ∧
      s.mem.readSize .q s.regs.rsp = stop := by
  obtain ⟨t, events, run, pc, effect, frame⟩ := entry_slot_effect p source clock keys regions
  obtain ⟨u, other, run', pc', sp, rax, r15, r14, r13, r12, rbp, rbx, live, ret⟩ :=
    entry_return_abi_from_bounds p.termination lower upper
  have same := (run.finished_unique run' pc pc').1
  subst u
  exact ⟨t, events, run, pc, effect, frame, sp, r15, r14, r13, r12, rbp, rbx, live, ret⟩

end Discv5.SessionPut.X86_64
