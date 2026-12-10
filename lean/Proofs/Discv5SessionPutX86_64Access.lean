import Proofs.Discv5SessionPutX86_64ExitReads
import Proofs.Discv5SessionPutX86_64ChildPermissions
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem entry_access_and_peer {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (writeValid : (writeKeyLoan s).Valid) (readValid : (readKeyLoan s).Valid)
    (clockValid : (clockLoan s).Valid)
    (images : Images s.rip s) (separate : ImagesSeparate s) (clear : s.flags.df = false)
    (executable : ∀ q, ImageByte s.rip q → authority.exec q)
    (readable : ∀ q, ReadRegion s q → authority.read q)
    (writable : ∀ q, (privateStack s).Contains q ∨ (outputSlot s).Contains q → authority.write q) :
    ∃ final events, Replay s.rip stop s events final ∧ final.rip = stop ∧
      events.length ≤ 157585 ∧
      (∀ e ∈ events, Permissions authority e ∧ ReadBound s e ∧ WriteBound s e ∧
        ∀ j < e.length, ImageByte s.rip (e.pc + BitVec.ofNat 64 j)) ∧
      ∀ mid before, Replay s.rip stop s before mid → ∀ a v,
        ¬ImageByte s.rip a → ¬ReadRegion s a → ¬(privateStack s).Contains a →
        ¬(outputSlot s).Contains a →
        ∃ suffix output, events = before ++ suffix ∧
          Replay s.rip stop {mid with mem := mid.mem.write a v} suffix output ∧ RelatedPatch final output a v := by
  obtain ⟨final, events, run, pc, length, bounds⟩ :=
    entry_fetch_and_write_permissions p source clock keys regions lower upper images separate clear executable writable
  obtain ⟨t, trace, tr, tp, _, _, _, _, _, _, _, _, _, reads⟩ :=
    entry_to_return_wr p.termination lower upper writeValid readValid clockValid
  obtain ⟨same, eq⟩ := run.finished_unique tr pc tp
  subst t
  subst trace
  obtain ⟨u, other, ur, up, peer⟩ := entry_peer_commutes p source clock keys regions lower upper images separate clear
  obtain ⟨same, eq⟩ := run.finished_unique ur pc up
  subst u
  subst other
  refine ⟨final, events, run, pc, length, ?_, ?_⟩
  · intro e member
    have access := bounds e member
    have readBound := reads.2 e member
    refine ⟨⟨fun j hj => (access.1 j hj).2, ?_, fun q n write j hj => (access.2 q n write j hj).2⟩,
      readBound, (fun q n write j hj => (access.2 q n write j hj).1),
      (fun j hj => (access.1 j hj).1)⟩
    intro q n read j hj
    exact readable _ (readBound q n read j hj)
  · intro mid before replay a v codeAway readAway stackAway outputAway
    apply peer mid before replay a v codeAway _ stackAway outputAway
    intro e member q n read j hj equal
    apply readAway
    rw [← equal]
    exact reads.2 e member q n read j hj
theorem entry_complete_access_peer {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (writeValid : (writeKeyLoan s).Valid) (readValid : (readKeyLoan s).Valid)
    (clockValid : (clockLoan s).Valid)
    (images : Images s.rip s) (separate : ImagesSeparate s) (clear : s.flags.df = false)
    (executable : ∀ q, ImageByte s.rip q → authority.exec q)
    (readable : ∀ q, ReadRegion s q → authority.read q)
    (writable : ∀ q, (privateStack s).Contains q ∨ (outputSlot s).Contains q → authority.write q) :
    ∃ final events, Replay s.rip stop s events final ∧ final.rip = stop ∧
      SlotEffect s final ∧ Frame s final ∧ ABI s final ∧ events.length ≤ 157585 ∧
      (∀ e ∈ events, Permissions authority e ∧ ReadBound s e ∧ WriteBound s e ∧
        ∀ j < e.length, ImageByte s.rip (e.pc + BitVec.ofNat 64 j)) ∧
      (∀ mid before, Replay s.rip stop s before mid → before.length ≤ 157585 ∧ Ambient mid = Ambient s ∧
        (∀ e ∈ before, Permissions authority e ∧ ReadBound s e ∧ WriteBound s e) ∧
        ∃ suffix, events = before ++ suffix ∧ Replay s.rip stop mid suffix final) ∧
      ∀ mid before, Replay s.rip stop s before mid → ∀ a v,
        ¬ImageByte s.rip a → ¬ReadRegion s a → ¬(privateStack s).Contains a →
        ¬(outputSlot s).Contains a →
        ∃ suffix output, events = before ++ suffix ∧
          Replay s.rip stop {mid with mem := mid.mem.write a v} suffix output ∧ RelatedPatch final output a v := by
  obtain ⟨final, events, run, pc, effect, frame, abi, length, prefixes⟩ :=
    entry_bounded_progress p source clock keys regions lower upper images separate clear
  obtain ⟨u, other, ur, up, _, access, peer⟩ :=
    entry_access_and_peer p source clock keys regions lower upper writeValid readValid clockValid
      images separate clear executable readable writable
  obtain ⟨same, eq⟩ := run.finished_unique ur pc up
  subst u
  subst other
  refine ⟨final, events, run, pc, effect, frame, abi, length, access, ?_, peer⟩
  intro mid before replay
  obtain ⟨size, ambient, writes, suffix, split, rest⟩ := prefixes mid before replay
  refine ⟨size, ambient, ?_, suffix, split, rest⟩
  intro e member
  have all : e ∈ events := by rw [split]; exact List.mem_append_left suffix member
  have h := access e all
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end Discv5.SessionPut.X86_64
