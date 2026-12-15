import Proofs.Discv5ShellReceiveMacOSX86Native
import Requirements.Discv5ShellNowARM64System

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellReceive.MacOS.X86_64 (NativeRequest Service)
abbrev ABICompletion := Discv5.ShellNow.ARM64.System.Completion

inductive NativeService where
  | timebase
  | continuous
  | common (service : Service)
  deriving DecidableEq

def NativeService.symbol : NativeService → String
  | .timebase => "_mach_timebase_info"
  | .continuous => "_mach_continuous_time"
  | .common s => s.symbol

def serviceAt : Nat → Option NativeService
  | 48 => some .timebase
  | 92 => some .continuous
  | 172 | 236 | 396 | 500 | 596 | 628 => some (.common .cancellationState)
  | 176 => some (.common .openQueue)
  | 188 => some (.common .currentThread)
  | 308 => some (.common .armQueue)
  | 360 | 700 => some (.common .poll)
  | 428 => some (.common .allocateSet)
  | 524 => some (.common .select)
  | 560 | 576 | 648 | 836 => some (.common .errnoPointer)
  | 752 => some (.common .receive)
  | 912 => some (.common .releaseSet)
  | 924 => some (.common .closeQueue)
  | _ => none

theorem services_exact : armImages.all
    (fun i => (serviceAt i.callOffset).map NativeService.symbol == some i.symbol) = true := by decide +kernel

inductive Request where
  | timebase (output : Address)
  | continuous
  | common (request : NativeRequest)

def request (service : NativeService) (s : State) : Request :=
  let get := fun n : BitVec 5 => s.readReg64 (.gpr n)
  let word := fun n : BitVec 5 => UInt32.ofBitVec ((get n).truncate 32)
  match service with
  | .timebase => .timebase (get 0)
  | .continuous => .continuous
  | .common service => .common (match service with
    | .cancellationState => .cancelState (word 0) (get 1)
    | .openQueue => .queue
    | .currentThread => .self
    | .armQueue => .timer (word 0) (get 1) (word 2) (get 3) (word 4) (word 5) (get 6)
    | .poll => .poll (get 0) (word 1) (word 2)
    | .allocateSet => .allocate (get 0) (get 1)
    | .select => .select (word 0) (get 1) (get 2) (get 3) (get 4)
    | .errnoPointer => .errno
    | .receive => .datagram (word 0) (get 1) (get 2).toNat (word 3) (get 4) (get 5)
    | .releaseSet => .release (get 0)
    | .closeQueue => .close (word 0))

/-- Same synchronous platform ABI boundary as the named raw clock leaf.
Only the relevant native call's separately typed memory copyout is added.
A tail-call close consumes the cleanup callback's existing link. -/
def nativeReturn (completion : ABICompletion) (s : State) (memory : Memory) : State :=
  (completion.state s).setMem memory

theorem native_return_aapcs (c : ABICompletion) (s : State) (m : Memory) :
    let t := nativeReturn c s m
    t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.readReg64 .x0 = c.value ∧
      t.mem = m ∧ t.status = s.status ∧
      (∀ i : BitVec 5, 18 ≤ i.toNat → i ≠ 30 → t.regs.read i = s.regs.read i) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i preserved notLink
  have nonzero : i ≠ 0#5 := by
    rintro rfl
    simp at preserved
  simp [nativeReturn, Discv5.ShellNow.ARM64.System.Completion.state, State.setMem, RegFile.read, nonzero,
    show ¬i.toNat < 18 by omega, show i ≠ 30#5 from notLink]

end Discv5.ShellReceive.MacOS.ARM64
