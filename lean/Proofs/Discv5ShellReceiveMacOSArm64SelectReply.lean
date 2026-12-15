import Proofs.Discv5ShellReceiveMacOSArm64SelectEntry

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

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Discv5.ShellReceive.MacOS.X86_64 (selectByte)

def selectedBytes (x y : BitVec 32) (fd timer : Bool) :=
  (List.range (bitmapBytes x y)).map (selectByte x.toNat y.toNat fd timer)

def selectedMem (c : Context) (m : Memory) (p : Address) (x y : BitVec 32) :
    SelectCompletion due origin → Memory
  | .error err _ => m.write32 c.process.errnoAddress err.toBitVec
  | .socket timer => m.writeBytes p (selectedBytes x y true timer)
  | .queue .. => m.writeBytes p (selectedBytes x y false true)
  | .allocationError .. | .pending | .canceled => m

def selectCode : SelectCompletion due origin → Option (BitVec 32)
  | .error .. => some 0xffffffff
  | .socket timer => some (if timer then 2 else 1)
  | .queue .. => some 1
  | .allocationError .. | .pending | .canceled => none

structure SelectOutput (r : SelectCompletion due origin) where
  value : Address
  low : selectCode r = some (value.truncate 32)

def waitReply (c : Context) (s : State) (p : Address) (x y : BitVec 32)
    (r : SelectCompletion due origin) (out : SelectOutput r) : ServiceReturn :=
  ⟨out.value,selectedMem c s.mem p x y r⟩

theorem wait_model (c : Context) (s : State) (p : Address) (x y : BitVec 32)
    (r : SelectCompletion due origin) (out : SelectOutput r) :
    ∃ canonical, selectReturn c.process s.mem p x.toNat y.toNat r = some canonical ∧
      (waitReply c s p x y r out).memory = canonical.memory ∧
      out.value.truncate 32 = canonical.value.truncate 32 := by
  have word := out.low
  cases r with
  | pending | canceled | allocationError => cases word
  | error | queue => exact ⟨_,rfl,rfl,(Option.some.inj word).symm⟩
  | socket timer => cases timer <;> exact ⟨_,rfl,rfl,(Option.some.inj word).symm⟩

theorem select_changed (m : Memory) (p : Address) (x y : BitVec 32) (fd timer : Bool) :
    Changes (Within p (bitmapBytes x y)) m (m.writeBytes p (selectedBytes x y fd timer)) := by
  apply (Changes.refl _ _).bytes
  rw [selectedBytes,List.length_map,List.length_range]
  exact set_allowed _ _

theorem select_delta (c : Context) (m : Memory) (p : Address) (x y : BitVec 32)
    (r : SelectCompletion due origin) :
    Changes (setWrites c p x y) m (selectedMem c m p x y r) := by
  cases r with
  | error err _ =>
    exact (Changes.refl _ _).word err.toBitVec (a := c.process.errnoAddress)
      (fun i hi => .inr (.inr ⟨i,hi,rfl⟩))
  | socket timer => exact bitmap_change c (select_changed m p x y true timer)
  | queue => exact bitmap_change c (select_changed m p x y false true)
  | allocationError | pending | canceled => exact Changes.refl ..

theorem select_loans (a : Area c) (space : SetSpace c s.mem p x y) (h : Active c s)
    (r : SelectCompletion due origin) :
    ErrorLoans c.base c.stop c.exports c.process c.sp c.event (selectedMem c s.mem p x y r) := by
  cases r with
  | error err _ => exact h.loans.word a.errno err.toBitVec
  | socket | queue =>
    apply h.loans.bytes
    rw [selectedBytes,List.length_map,List.length_range]; exact space.span
  | allocationError | pending | canceled => exact h.loans

theorem select_pointer (a : Area c) (space : SetSpace c m p x y) (r : SelectCompletion due origin) :
    (selectedMem c m p x y r).read64 (c.sp+264) = m.read64 (c.sp+264) := by
  cases r with
  | error err _ =>
    apply same_word
    intro i hi
    have away := a.tls (264+i) (by omega)
    rw [BitVec.ofNat_add] at away
    rw [BitVec.add_assoc]
    exact word_outside _ _ away
  | socket timer => exact heap_stack space (select_changed m p x y true timer) 264 (by decide)
  | queue => exact heap_stack space (select_changed m p x y false true) 264 (by decide)
  | allocationError | pending | canceled => rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
