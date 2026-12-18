import ImportedProofs.Secp256k1ECDH.X86_64.FirstReturn

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

structure ScheduleAuthority (base : Val) (a : Authority) (scope : BorrowScope) (s : Cpu) : Prop where
  rights : ScopedAuthority scope a
  textValid : ∀ im, (routine base im).Valid
  textOutside : ∀ im, ¬ (routine base im).Contains (s.mem.readSize .q (s.regs.get .rsp))
  textProtected : ∀ im p, (routine base im).Contains p → scope.protected p

theorem scheduled_return {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    {scope : BorrowScope} (env : Environment scope) (auth : ScheduleAuthority base a scope s)
    (run : LinkedReplay (familyAt base) a s events t) (tick : Nat) :
    ∃ m, LinkedSchedule (familyAt base) a env tick s events {t with mem := m} ∧
      (∀ p, scope.protected p → m.read p = t.mem.read p) ∧
      platformState {t with mem := m} = platformState s ∧
      (∀ p, scope.protected p → ¬ a.writable p → m.read p = s.mem.read p) ∧
      (∀ e ∈ events, e.1 ≠ s.mem.readSize .q (s.regs.get .rsp)) ∧
      (∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) := by
  have codeProtected (i : Image) (j : Nat) (hj : j < byteLength ((familyAt base).bytes i)) :
      scope.protected ((familyAt base).address i + BitVec.ofNat 64 j) :=
    auth.textProtected i _ (caller_region_contains_offset _ (auth.textValid i) j hj)
  obtain ⟨m, schedule, kept⟩ := run.scheduled env auth.rights codeProtected tick s.mem (KeepsBorrowed.refl _ _)
  refine ⟨m, ?_, kept, run.keeps_platform,
    fun p hold readOnly => (kept p hold).trans (run.keeps_unwritable p readOnly),
    trace_before_return run auth.textValid auth.textOutside, run.borrowed_accesses auth.rights⟩
  cases s
  exact schedule

theorem Resources.scheduleAuthority {s : Cpu} {a : Authority} (h : Resources s a) :
    ScheduleAuthority s.rip a (scope s) s :=
  ⟨h.rights, fun i => (h.entry.routineBound i).1,
    fun i hit => h.entry.outsideLink ((h.entry.routineBound i).2 _ hit),
    fun i p hit => .inl (.inr (.inl ((h.entry.routineBound i).2 p hit)))⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
