import ImportedProofs.Discv5PacketEncode.X86_64Ciphers
import Proofs.AES128CTR.X86PlatformFrame

namespace Discv5.PacketEncode.X86_64

open X86 Crypto.Baseline
open Crypto.AES128CTR.X86_64
open Crypto.X86_64 (Environment Event MemoryEffect ObservedByte ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.AES128GCMAE.X86_64 (family)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem ctr_write_effect (op : Instr) (s : Cpu) (data : List DataAccess)
    (known : CtrLocalForm op) (live : s.ms = none) (seen : ctrAccesses s op = some data) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step op s).mem = effect.apply s.mem := by
  cases known with
  | scalar shape =>
    obtain ⟨effect, touches, mem, _⟩ :=
      Crypto.X86_64.scalar_memory_effect op s s.mem data shape (ctr_scalar_accesses shape ▸ seen)
        (fun _ _ => rfl)
    exact ⟨effect, touches, mem⟩
  | call displacement shape =>
    subst op
    by_cases canon : canonical (s.rip + 5#64 + displacement) = true
    · rw [step_call_rel (s := s) _ live canon]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at seen
      obtain rfl := Option.some.inj seen
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_⟩
      simp [step, Cpu.stopped, live, Cpu.halt, canon, MemoryEffect.apply]
  | select shape =>
    subst op
    refine ⟨.none, fun _ h => h.elim, ?_⟩
    simp [X86.step, Cpu.stopped, live, MemoryEffect.apply, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip]
  | lastRound shape =>
    subst op
    rw [step_setcc_reg .ne .rdx live]
    exact ⟨.none, fun _ h => h.elim, rfl⟩
  | complement r shape =>
    subst op
    rw [step_not_reg .q r live]
    exact ⟨.none, fun _ h => h.elim, rfl⟩

theorem mask_platform {base : Val} {a : Authority} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s out : Cpu} {events : List Event} (run : CtrScheduledRun base a env tick s events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | @step tick s out routine op tail data live fetched form seen grants race rest ih =>
    exact ih.trans (form.platform {s with mem := env.memory tick s} live)

theorem mask_frame {base : Val} {a : Authority} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : CtrScheduledRun base a env tick s events out)
    (p : Val) (stable : ∀ i t, (env.memory i t).read p = t.mem.read p)
    (outside : ∀ e ∈ events, ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p) :
    out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step tick s out routine op tail data live fetched form seen grants race rest ih =>
    have observed := (ctr_accesses_overlay s (env.memory tick s) op).trans seen
    obtain ⟨effect, writes, applied⟩ := ctr_write_effect op {s with mem := env.memory tick s} data form live observed
    have untouched (hit : effect.touches p) : False := outside _ List.mem_cons_self (writes p hit)
    have final := ih (fun e h => outside e (.tail _ h))
    rw [applied, effect.frame _ _ untouched] at final
    exact final.trans (stable tick s)

theorem seal_frame {base : Val} {a : Authority} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule (family base) a env tick s events out)
    (p : Val) (stable : ∀ i t, (env.memory i t).read p = t.mem.read p)
    (outside : ∀ e ∈ events, ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p) :
    out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step tick s out routine op tail data live fetched form seen grants rest ih =>
    have observed := ((family base).observes_overlay routine s (env.memory tick s) op).trans seen
    obtain ⟨effect, writes, applied, _⟩ := (family base).memory_effect form
      {s with mem := env.memory tick s} (env.memory tick s) data live observed (fun _ _ => rfl)
    have untouched (hit : effect.touches p) : False := outside _ List.mem_cons_self (writes p hit)
    have final := ih (fun e h => outside e (.tail _ h))
    rw [applied, effect.frame _ _ untouched] at final
    exact final.trans (stable tick s)

end Discv5.PacketEncode.X86_64
