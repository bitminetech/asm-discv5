import ImportedProofs.Secp256k1Verify.X86_64.Accepted
import ImportedProofs.Secp256k1Verify.X86_64.Reject
import ImportedProofs.Secp256k1Verify.X86_64.RZeroReject
import ImportedProofs.Secp256k1Verify.X86_64.FirstReturn

namespace Discv5.Imported.Secp256k1Verify.X86_64
open X86
open Crypto.Baseline (Authority KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event ReportedAccess savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (returnPC maxSteps)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def nativeInput (s : Cpu) : Input := ⟨inputTag s,inputX s,hashValue s,rValue s,sValue s⟩

structure NativeResult (s out : Cpu) : Prop where
  pc : out.rip = returnPC s
  sp : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState s
  status : out.regs.get .rax = BitVec.ofNat 64 (reference (nativeInput s)).status
  frame : ∀ p, (scope s).protected p → ¬ (stack s).Contains p → ¬ (output s).Contains p →
    out.mem.read p = s.mem.read p
  result : match reference (nativeInput s) with
    | .invalidKey => ∀ p, (output s).Contains p → out.mem.read p = s.mem.read p
    | .checked valid => out.mem.readSize .q (s.regs.get .rcx) = if valid then 1#64 else 0#64

private theorem Entry.serial_checked {s : Cpu} {a : Authority} (h : Entry s a) {valid : Bool}
    (referenceResult : reference (nativeInput s) = .checked valid)
    {u out : Cpu} {events : List Event} (run : LinkedReplay (fullFamily s.rip) a s events out)
    (done : Finished s u out) (outputValue : out.mem.readSize .q (s.regs.get .rcx) =
      (if valid then 1#64 else 0#64))
    (frame : ∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.read p = s.mem.read p)
    (bound : events.length ≤ acceptedBound) :
    ∃ out events, LinkedReplay (fullFamily s.rip) a s events out ∧ NativeResult s out ∧
      events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ returnPC s) := by
  refine ⟨out,events,run,⟨done.pc,done.stack,done.registers,done.live,run.keeps_platform,?_ ,
    fun p _ noStack noOutput => frame p noStack noOutput,?_⟩,bound,h.before_return run⟩
  · rw [referenceResult]
    exact done.status
  · rwa [referenceResult]

theorem Entry.serial {s : Cpu} {a : Authority} (h : Entry s a)
    (rights : ScopedAuthority (scope s) a) (curve : CurveConstants s) (field : FieldConstants s)
    (align : s.rip.toNat % 8 = 0) :
    ∃ out events, LinkedReplay (fullFamily s.rip) a s events out ∧ NativeResult s out ∧
      events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ returnPC s) := by
  cases key : liftX (inputTag s) (inputX s) with
  | none =>
    obtain ⟨out,events,run,closed,n,_⟩ := h.reject rights key
    have path := widen_replay run
    have noKey : reference (nativeInput s) = .invalidKey := invalid_key_priority _ key
    refine ⟨out,events,path,⟨closed.pc,closed.restoredStack,closed.registers,closed.live,path.keeps_platform,?_,
      fun p _ noStack _ => closed.memory p noStack,?_⟩,?_,h.before_return path⟩
    · rw [noKey]
      exact closed.status
    · rw [noKey]
      exact fun p hit => closed.memory p (fun stk => h.stackOutput p ⟨stk,hit⟩)
    · unfold acceptedBound; omega
  | some point =>
    have admitted : liftX (inputTag s) (inputX s) ≠ none := by rw [key]; exact Option.some_ne_none _
    have invalid (bad : ¬ (0 < rValue s ∧ rValue s < order ∧ 0 < sValue s ∧ sValue s ≤ halfOrder)) :
        reference (nativeInput s) = .checked false :=
      invalid_signature _ key (decide_eq_false bad)
    by_cases zero : rValue s = 0
    · obtain ⟨_,out,events,_,run,done,value,frame,n⟩ := h.reject_zero_r rights admitted zero
      exact h.serial_checked (invalid (by omega)) (widen_replay run) done value frame (by unfold acceptedBound; omega)
    by_cases large : order ≤ rValue s
    · obtain ⟨_,out,events,run,done,value,frame,n⟩ := h.reject_large_r curve rights admitted large
      exact h.serial_checked (invalid (by omega)) (widen_replay run) done value frame (by unfold acceptedBound; omega)
    by_cases badS : sValue s = 0 ∨ halfOrder < sValue s
    · obtain ⟨_,out,events,run,done,value,frame,n⟩ := h.reject_s curve rights admitted zero (by omega) badS
      exact h.serial_checked (invalid (by omega)) (widen_replay run) done value frame (by unfold acceptedBound; omega)
    have sig : signatureAllowed (rValue s) (sValue s) = true := by
      apply decide_eq_true
      omega
    have result : reference (nativeInput s) = .checked (acceptedResult s point) := by
      unfold reference nativeInput acceptedResult
      dsimp only
      rw [key, sig]
      rfl
    obtain ⟨_,out,events,run,done,value,frame,n⟩ := h.accepted curve field rights align key (by omega)
      (by omega) (by omega) (by omega)
    exact h.serial_checked result run done value frame n

private theorem Entry.output_agreement {s u : Cpu} {a : Authority} (h : Entry s a) {m : Mem}
    (same : KeepsBorrowed (scope s) u.mem.read m.read) :
    m.readSize .q (s.regs.get .rcx) = u.mem.readSize .q (s.regs.get .rcx) := by
  have words := read_word_of_agreement u.mem m (output s) h.outputWrite.extent
    (fun p hit => same p (.inr (.inr hit))) 0 (by change _ ≤ 8; decide)
  simpa only [output, BitVec.add_zero] using words

theorem Entry.scheduled_result {s : Cpu} {a : Authority} (h : Entry s a)
    (rights : ScopedAuthority (scope s) a) (curve : CurveConstants s) (field : FieldConstants s)
    (align : s.rip.toNat % 8 = 0) (env : Environment (scope s)) (tick : Nat) :
    ∃ out events, LinkedSchedule (fullFamily s.rip) a env tick s events out ∧ NativeResult s out ∧
      events.length ≤ acceptedBound ∧ (∀ e ∈ events, e.1 ≠ returnPC s) ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess (scope s) (ReportedAccess e.1 e.2.1 e.2.2)) := by
  obtain ⟨serial,events,path,result,n,first⟩ := h.serial rights curve field align
  obtain ⟨m,run,kept⟩ := path.scheduled env rights h.code_within tick s.mem (KeepsBorrowed.refl _ _)
  refine ⟨{serial with mem := m},events,run,⟨result.pc,result.sp,result.registers,result.live,result.platform,
    result.status,fun p held noStack noOut => (kept p held).trans (result.frame p held noStack noOut),?_⟩,
    n,first,path.borrowed_accesses rights⟩
  have word := result.result
  cases referenceResult : reference (nativeInput s) with
  | invalidKey =>
    rw [referenceResult] at word
    exact fun p hit => (kept p (.inr (.inr hit))).trans (word p hit)
  | checked yes =>
    rw [referenceResult] at word
    exact (h.output_agreement kept).trans word

end Discv5.Imported.Secp256k1Verify.X86_64
