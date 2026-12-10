import Proofs.Discv5SessionPutX86_64ExitLength
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000

theorem entry_bounded_progress {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (images : Images s.rip s) (separate : ImagesSeparate s) (clear : s.flags.df = false) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      SlotEffect s t ∧ Frame s t ∧ ABI s t ∧ events.length ≤ 157585 ∧
      (∀ u partialEvents, Replay s.rip stop s partialEvents u →
        partialEvents.length ≤ 157585 ∧ Ambient u = Ambient s ∧
        (∀ e ∈ partialEvents, WriteBound s e) ∧
        ∃ suffix, events = partialEvents ++ suffix ∧ Replay s.rip stop u suffix t) := by
  obtain ⟨t, events, run, pc, effect, frame, abi, prefixes⟩ :=
    complete_and_prefix_abi p source clock keys regions lower upper images separate clear
  obtain ⟨u, other, run2, pc2, _, _, _, _, _, _, _, _, _, bound, length⟩ :=
    entry_to_return_wl p.termination lower
  obtain ⟨same, trace⟩ := run.finished_unique run2 pc pc2
  subst u
  subst other
  refine ⟨t, events, run, pc, effect, frame, abi, length, ?_⟩
  intro u partialEvents path
  obtain ⟨shorter, ambient, writes, suffix, split, rest⟩ := prefixes u partialEvents path
  exact ⟨by omega, ambient, writes, suffix, split, rest⟩

end Discv5.SessionPut.X86_64
