import ImportedProofs.Secp256k1Decompress.X86_64.Accept
import ImportedProofs.Secp256k1Decompress.X86_64.Reject
import ImportedProofs.Secp256k1Decompress.X86_64.FirstReturn

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Environment Event ReportedAccess byteView byteView_read savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (returnPC)

def outputAt (s out : Cpu) : List UInt8 :=
  coordinateAt (byteView out.mem) (output s).base ++
  coordinateAt (byteView out.mem) ((output s).base + 32#64)

structure Result (s out : Cpu) : Prop where
  pc : out.rip = returnPC s
  sp : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState s
  status : out.regs.get .rax = BitVec.ofNat 64 (status (reference (inputTag s) (inputX s)))
  frame : ∀ p, (scope s).protected p → ¬ (stack s).Contains p → ¬ (output s).Contains p →
    out.mem.read p = s.mem.read p
  result : match reference (inputTag s) (inputX s) with
    | none => ∀ p, (output s).Contains p → out.mem.read p = s.mem.read p
    | some bytes => outputAt s out = bytes

theorem Entry.serial {s : Cpu} {a : Authority} (h : Entry s a) (rights : ScopedAuthority (scope s) a) :
    ∃ out events, LinkedReplay (family s.rip) a s events out ∧ Result s out ∧
      events.length ≤ maxSteps ∧ (∀ event ∈ events, event.1 ≠ returnPC s) ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.read p = s.mem.read p) := by
  cases valid : liftX (inputTag s) (inputX s) with
  | none =>
    obtain ⟨out, events, run, done, cost, _⟩ := h.reject rights valid
    refine ⟨out, events, run, ⟨done.pc, done.restoredStack, done.registers, done.live,
      run.keeps_platform, ?_, (fun p _ offStack _ => done.memory p offStack), ?_⟩, ?_,
      h.before_return run, fun p offStack _ => done.memory p offStack⟩
    · rw [reference, valid]
      exact done.status
    · rw [reference, valid]
      exact fun p o => done.memory p (fun scratch => h.stackOutput p ⟨scratch, o⟩)
    · unfold maxSteps
      omega
  | some point =>
    obtain ⟨out, events, run, done, cost, _⟩ := h.accept rights valid
    refine ⟨out, events, run, ⟨done.pc, done.sp, done.registers, done.live,
      run.keeps_platform, ?_, (fun p _ offStack offOut => done.frame p offStack offOut), ?_⟩, cost,
      h.before_return run, done.frame⟩
    · rw [reference, valid]
      exact done.status
    · rw [reference, valid]
      exact done.result

private theorem Entry.output_agreement {s t : Cpu} {a : Authority} (h : Entry s a) {m : Mem}
    (same : KeepsBorrowed (scope s) t.mem.read m.read) : outputAt s {t with mem := m} = outputAt s t := by
  have agreement (off : Nat) (fits : off + 32 ≤ 64) :
      coordinateAt (byteView m) ((output s).base + BitVec.ofNat 64 off) =
      coordinateAt (byteView t.mem) ((output s).base + BitVec.ofNat 64 off) := by
    unfold coordinateAt
    congr 1
    funext i
    simp only [byteView_read]
    apply congrArg UInt8.ofBitVec
    apply same
    right
    right
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ h.outputWrite.extent _ (by change _ < 64; have := i.isLt; omega)
  unfold outputAt
  have first := agreement 0 (by decide)
  simp only [BitVec.add_zero] at first
  rw [first, agreement 32 (by decide)]

theorem Entry.scheduled_result {s : Cpu} {a : Authority} (h : Entry s a) (rights : ScopedAuthority (scope s) a)
    (env : Environment (scope s)) (tick : Nat) :
    ∃ out events, LinkedSchedule (family s.rip) a env tick s events out ∧ Result s out ∧
      events.length ≤ maxSteps ∧ (∀ event ∈ events, event.1 ≠ returnPC s) ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess (scope s) (ReportedAccess e.1 e.2.1 e.2.2)) := by
  obtain ⟨serial, events, path, result, cost, first, _⟩ := h.serial rights
  obtain ⟨memory, run, kept⟩ := path.scheduled env rights h.code_within tick s.mem (KeepsBorrowed.refl _ _)
  have same := h.output_agreement kept
  refine ⟨{serial with mem := memory}, events, run, ⟨result.pc, result.sp, result.registers, result.live,
    result.platform, result.status,
    (fun p held offStack offOut => (kept p held).trans (result.frame p held offStack offOut)), ?_⟩,
    cost, first, path.borrowed_accesses rights⟩
  cases valid : reference (inputTag s) (inputX s) with
  | none =>
    have frame := result.result
    rw [valid] at frame
    exact fun p hit => (kept p (.inr (.inr hit))).trans (frame p hit)
  | some bytes =>
    have produced := result.result
    rw [valid] at produced
    exact same.trans produced

end Discv5.Imported.Secp256k1Decompress.X86_64
