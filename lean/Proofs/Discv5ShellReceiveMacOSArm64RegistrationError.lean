import Proofs.Discv5ShellReceiveMacOSArm64ReleaseGrant

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive (validError DescriptorTable)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve release release_reserved)

variable {origin due : Nat} {q : Queue} {old : CancelState} {errno : UInt32}

inductive Failure : Registration origin due → UInt32 → Prop where
  | syscall (err : UInt32) (ok : validError .macos err) : Failure (.systemError err ok) err
  | receipt (err : UInt32) (ok : validError .macos err) : Failure (.receiptError err ok) err

theorem Failure.valid {r : Registration origin due} (h : Failure r errno) :
    validError .macos errno := by cases h <;> assumption

inductive FailureRun (c : Context) (s : State) (old : CancelState) (q : Queue)
    (lookupABI : ABICompletion) (abi : ReleaseABI) : List Observation → State → Prop where
  | syscall {front tail : List Observation} {v out : State}
      (read : LookupRun c Service.timerErrno s lookupABI front v)
      (last : ReleaseIdle c v old q abi tail out) :
      FailureRun c s old q lookupABI abi (front ++ tail) out
  | receipt {tr : List Observation} {out : State}
      (last : ReleaseIdle c s old q abi tr out) : FailureRun c s old q lookupABI abi tr out

theorem error_exit (a : Area c) (h : Active c s) (space : ReleaseSpace c s.mem old q)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 22) = 0)
    (r : Registration origin due) (failed : Failure r errno) (dest : RegistrationRoute c s r)
    (get : ABICompletion) (abi : ReleaseABI) :
    ∃ tr out, FailureRun c s old q get abi tr out ∧ tr.length ≤ 45 ∧ Reloaded s out ∧
      out.mem = idleBytes (released c s.mem abi.result) c.event (UInt64.ofNat errno.toNat).toBitVec ∧
      EventImage out.mem c.event (nativeIdle errno) := by
  have val : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  cases failed with
  | syscall err _ =>
    obtain ⟨front,v,call,k,act,site,f,flags,code⟩ := lookup Service.timerErrno loads_timed h dest.1 get
    rw [dest.2,val] at code
    obtain ⟨tail,out,run,n,restored,writes,event⟩ :=
      release_idle a act site (by rw [f.memory];exact space) abi safe (flags.trans clear) _ code
    rw [f.memory] at writes
    exact ⟨_,out,.syscall call run,by simp [n,k],f.saved.reload restored,writes,event⟩
  | receipt err _ =>
    obtain ⟨tail,out,run,n,restored,writes,event⟩ :=
      release_idle a h dest.1 space abi safe clear _ (dest.2.trans val)
    exact ⟨_,out,.receipt run,by omega,restored,writes,event⟩

structure Detached (old : CancelState) (table : DescriptorTable) (q : Queue) : Prop where
  pop : Ownership old ⟨.disabledForClose q,reserve table q,.disabled,q.handler⟩
    ⟨.handlerRemoved q,reserve table q,.disabled,q.previousHandler⟩
  close : Ownership old ⟨.handlerRemoved q,reserve table q,.disabled,q.previousHandler⟩
    ⟨.detached q,table,.disabled,q.previousHandler⟩
  restore : Ownership old ⟨.detached q,table,.disabled,q.previousHandler⟩
    ⟨.returned,table,old,q.previousHandler⟩

theorem detached (old : CancelState) {table : DescriptorTable} (fresh : Fresh table q) :
    Detached old table q := by
  have owner : reserve table q q.fd = some q.identity := by simp [reserve]
  have close := Ownership.detach (entryCancellation := old) (reserve table q) q owner
  rw [release_reserved table q fresh] at close
  exact ⟨.unlink _ _,close,.restore _ _ (by rw [fresh.free];simp)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
