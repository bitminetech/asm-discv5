import Proofs.Discv5SessionPutX86_64ExitWriteTrace
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem complete_slot_frame_abi {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (images : Images s.rip s) (separate : ImagesSeparate s) (clear : s.flags.df = false) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      SlotEffect s t ∧ Frame s t ∧ ABI s t ∧
      (∀ e ∈ events, WriteBound s e) ∧ Ambient t = Ambient s := by
  obtain ⟨t, events, run, pc, effect, frame, sp, r15, r14, r13, r12, rbp, rbx, live, ret⟩ :=
    entry_slot_frame_gprs p source clock keys regions (by omega) upper
  obtain ⟨u, other, run2, pc2, _, _, _, _, _, _, _, _, _, bound⟩ :=
    entry_to_return_w p.termination lower
  obtain ⟨same, traces⟩ := run.finished_unique run2 pc pc2
  subst u
  subst other
  have ambient := replay_ambient_of_safe_writes run images clear
    (fun e member => bounded_write_safe s e separate (bound e member))
  have ambientParts := ambient
  simp only [Ambient, Prod.mk.injEq] at ambientParts
  obtain ⟨xmm, mmx, mxcsr, fs, gs, df, oracle⟩ := ambientParts
  refine ⟨t, events, run, pc, effect, frame, ?_, bound, ambient⟩
  unfold ABI Discv5.SessionFind.X86_64.continuation
  exact ⟨pc.trans ret.symm, sp, rbx, rbp, r12, r13, r14, r15, by simp [xmm, mxcsr, mmx, fs, gs, df]⟩


theorem complete_and_prefix_abi {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (images : Images s.rip s) (separate : ImagesSeparate s) (clear : s.flags.df = false) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧ SlotEffect s t ∧ Frame s t ∧ ABI s t ∧
      (∀ u partEvents, Replay s.rip stop s partEvents u →
        partEvents.length ≤ events.length ∧ Ambient u = Ambient s ∧
        (∀ e ∈ partEvents, WriteBound s e) ∧
        ∃ suffix, events = partEvents ++ suffix ∧ Replay s.rip stop u suffix t) := by
  obtain ⟨t, events, run, pc, effect, frame, abi, writes, ambient⟩ :=
    complete_slot_frame_abi p source clock keys regions lower upper images separate clear
  refine ⟨t, events, run, pc, effect, frame, abi, ?_⟩
  intro u partEvents part
  have bound := part.bounded_by_finished run pc
  obtain ⟨suffix, split, rest⟩ := part.prefix_replay run bound
  have prefixWrites : ∀ e ∈ partEvents, WriteBound s e := by
    intro e member
    apply writes
    rw [split]
    exact List.mem_append_left suffix member
  have prefixAmbient := replay_ambient_of_safe_writes part images clear
    (fun e member => bounded_write_safe s e separate (prefixWrites e member))
  exact ⟨bound, prefixAmbient, prefixWrites, suffix, split, rest⟩

end Discv5.SessionPut.X86_64
