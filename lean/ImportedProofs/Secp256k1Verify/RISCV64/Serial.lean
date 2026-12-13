import ImportedProofs.Secp256k1Verify.RISCV64.Accepted
import ImportedProofs.Secp256k1Verify.RISCV64.RZeroReject

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (read8_of_cell)
open Secp256k1LiftX (liftX)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def nativeInput (s : CPU) : Input := ⟨inputTag s,inputX s,hashValue s,rValue s,sValue s⟩

structure NativeResult (s out : CPU) : Prop where
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10 = BitVec.ofNat 64 (reference (nativeInput s)).status
  frame : ∀ p, (scope s).protected p → ¬ (stack s).Contains p → ¬ (destination s).Contains p →
    out.mem.read8 p = s.mem.read8 p
  result : match reference (nativeInput s) with
    | .invalidKey => ∀ p, (destination s).Contains p → out.mem.read8 p = s.mem.read8 p
    | .checked valid => out.mem.read64 (s.reg 13) = if valid then 1#64 else 0#64

private theorem serial_checked {s : CPU} {valid : Bool}
    (referenceResult : reference (nativeInput s) = .checked valid)
    {u out : CPU} {events : List (List Access)} (run : Replay (images s.pc) s events out)
    (done : Finished s u out) (outputValue : out.mem.read64 (s.reg 13) = (if valid then 1#64 else 0#64))
    (frame : ∀ p, ¬ (stack s).Contains p → ¬ (destination s).Contains p → out.mem.cells p = s.mem.cells p)
    (bound : events.length ≤ acceptedBound) :
    ∃ out events, Replay (images s.pc) s events out ∧ NativeResult s out ∧ events.length ≤ acceptedBound := by
  refine ⟨out,events,run,⟨done.pc,done.stack,done.registers,?_,
    fun p _ noStack noOutput => read8_of_cell p (frame p noStack noOutput),?_⟩,bound⟩
  · rw [referenceResult]
    exact done.status
  · rwa [referenceResult]

theorem CallableEntry.serial {s : CPU} (c : CallableEntry s) (curve : CurveConstants s) :
    ∃ out events, Replay (images s.pc) s events out ∧ NativeResult s out ∧ events.length ≤ acceptedBound := by
  cases key : liftX (inputTag s) (inputX s) with
  | none =>
    obtain ⟨out,events,run,pc,sp,saved,status,frame,bound,_⟩ := c.reject_serial key
    have noKey : reference (nativeInput s) = .invalidKey := invalid_key_priority _ key
    refine ⟨out,events,run,⟨pc,sp,saved,?_,fun p _ noStack _ => frame p noStack,?_⟩,?_⟩
    · rw [noKey]
      exact status
    · rw [noKey]
      exact fun p hit => frame p (fun stk => c.geometry.stackOutput p ⟨stk,hit⟩)
    · unfold acceptedBound; omega
  | some point =>
    have admitted : liftX (inputTag s) (inputX s) ≠ none := by rw [key]; exact Option.some_ne_none _
    have invalid (bad : ¬ (0 < rValue s ∧ rValue s < order ∧ 0 < sValue s ∧ sValue s ≤ halfOrder)) :
        reference (nativeInput s) = .checked false :=
      invalid_signature _ key (decide_eq_false bad)
    by_cases zero : rValue s = 0
    · obtain ⟨_,out,events,_,run,done,value,frame,n⟩ :=
        c.geometry.reject_zero_r c.constants c.lift_fetch admitted zero
      exact serial_checked (invalid (by omega)) run done value frame (by unfold acceptedBound; omega)
    by_cases large : order ≤ rValue s
    · obtain ⟨_,out,events,run,done,value,frame,n⟩ := c.reject_large_r curve admitted large
      exact serial_checked (invalid (by omega)) run done value frame (by unfold acceptedBound; omega)
    by_cases badS : sValue s = 0 ∨ halfOrder < sValue s
    · obtain ⟨_,out,events,run,done,value,frame,n⟩ := c.reject_s curve admitted zero (by omega) badS
      exact serial_checked (invalid (by omega)) run done value frame (by unfold acceptedBound; omega)
    have sig : signatureAllowed (rValue s) (sValue s) = true := by
      apply decide_eq_true
      omega
    have result : reference (nativeInput s) = .checked (acceptedResult s point) := by
      unfold reference nativeInput acceptedResult
      dsimp only
      rw [key,sig]
      rfl
    obtain ⟨_,out,events,run,done,value,frame,n⟩ := c.accepted curve key
      (by omega) (by omega) (by omega) (by omega)
    exact serial_checked result run done value frame n

end Discv5.Imported.Secp256k1Verify.RISCV64
