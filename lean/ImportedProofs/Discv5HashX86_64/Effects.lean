import ImportedProofs.Discv5HashX86_64.Audit
import Proofs.Keccak256.X86Equal

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ObservedByte ReportedAccess platformState scalar_platform_frame)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.Copy.X86_64 (copyBytes iteration iterationExit)
open Crypto.HMACSHA256.X86_64 (localAccesses)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

theorem LocalPath.platform {base : Val} {s out : Cpu} {events : List Event}
    (path : LocalPath base s events out) : platformState out = platformState s := by
  induction path with
  | done => rfl
  | @step curr out i data events live direction form fetched observation _ ih =>
    apply ih.trans
    cases form with
    | scalar allowed => exact scalar_platform_frame i curr allowed
    | call shape =>
      obtain ⟨delta, op⟩ := shape
      rcases i with ⟨op', size⟩
      change op' = .call (.rel delta) at op
      subst op'
      simp only [X86.step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false]
      simp only [Op.lockIllegal]
      split <;> (try split) <;> simp [platformState, Cpu.halt, Cpu.push, Cpu.writeMem, Cpu.setReg, Cpu.setRip, live]
    | copy shape =>
      subst i
      by_cases empty : curr.regs.rcx = 0
      · rw [iterationExit curr live empty]; rfl
      · rw [iteration curr live direction empty]; rfl

theorem LocalSchedule.noPeerFrame {base : Val} {scope : BorrowScope}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LocalSchedule base (noPeer scope) tick s events out)
    (allowed : ∀ e ∈ events, AllowedEvent scope e)
    (p : Val) (outside : ¬scope.exclusive p) :
    out.mem.read p = s.mem.read p := by
  induction run with
  | done => rfl
  | step _ _ _ frame _ _ ih =>
    exact (ih (fun e mem => allowed _ (List.mem_cons_of_mem _ mem))).trans
      (frame _ (fun write => outside ((allowed _ List.mem_cons_self).2.1 _ write)))

private theorem sha_no_peer_frame {base : Val} {scope : BorrowScope}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : Crypto.X86_64.ScheduledExecution base (noPeer scope) tick s events out)
    (allowed : ∀ e ∈ events, AllowedEvent scope e)
    (p : Val) (outside : ¬scope.exclusive p) :
    out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | cons _ _ _ frame _ _ ih =>
    exact (ih (fun e mem => allowed _ (List.mem_cons_of_mem _ mem))).trans
      (frame _ (fun write => outside ((allowed _ List.mem_cons_self).2.1 _ write)))

private theorem keccak_no_peer_frame {base : Val} {authority : Authority} {scope : BorrowScope}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : Crypto.Keccak256.X86_64.ScheduledExecution base authority (noPeer scope) tick s events out)
    (direction : s.flags.df = false)
    (allowed : ∀ e ∈ events, AllowedEvent scope e)
    (p : Val) (outside : ¬scope.exclusive p) :
    out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step tick curr out i events accesses live known _ observe _ _ tail ih =>
    have platform := Crypto.Keccak256.X86_64.modeled_platform i curr known live direction
    have df : (X86.step i curr).flags.df = false :=
      (congrArg (fun state => state.2.2.2.2.2) platform).trans direction
    obtain ⟨effect, writes, memory, _⟩ := Crypto.Keccak256.X86_64.modeled_memory_effect
      i curr curr.mem accesses known live direction observe (fun _ _ => rfl)
    have noTouch : ¬effect.touches p :=
      fun hit => outside ((allowed _ List.mem_cons_self).2.1 _ (writes _ hit))
    have one : (X86.step i curr).mem.read p = curr.mem.read p :=
      (congrArg (fun m : Mem => m.read p) memory).trans (effect.frame _ _ noTouch)
    exact (ih df (fun e member => allowed _ (List.mem_cons_of_mem _ member))).trans one

theorem DigestExecution.noPeerFrame {base sha keccak : Val} {prep out : Cpu} {message : Crypto.Reference.ByteList}
    {scope : BorrowScope} {tick : Nat} {memory : Mem} {events : List Event}
    (run : DigestExecution base sha keccak prep message (noPeer scope) tick memory out events)
    (direction : prep.flags.df = false)
    (allowed : ∀ e ∈ events, AllowedEvent scope e)
    (p : Val) (outside : ¬scope.exclusive p) :
    out.mem.read p = memory.read p := by
  cases run with
  | sha _ run => exact sha_no_peer_frame run allowed p outside
  | keccak _ run => exact keccak_no_peer_frame run direction allowed p outside

end Discv5.Hash.X86_64
