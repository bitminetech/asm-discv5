import Proofs.Discv5ShellReceiveMacOSArm64RegistrationBranch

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

variable {origin due : Nat}

/-- The return type is int. Upper bits of x0 may be arbitrary. -/
structure RegisterOutput (r : Registration origin due) where
  value : Address
  low : r.result = some (value.truncate 32)

def registerMemory (c : Context) (m : Memory) : Registration origin due → Memory
  | .systemError err _ => m.write32 c.process.errnoAddress err.toBitVec
  | .receiptError err _ =>
    registrationBytes (registrationReceipt (err.toBitVec.zeroExtend 64)) m (c.sp+112)
  | .queued .. | .active .. => registrationBytes (registrationReceipt 0) m (c.sp+112)

def registerReply (c : Context) (s : State) (r : Registration origin due)
    (result : RegisterOutput r) : ServiceReturn :=
  ⟨result.value,registerMemory c s.mem r⟩

theorem register_model (c : Context) (s : State) (r : Registration origin due)
    (result : RegisterOutput r) :
    ∃ canonical, registrationReturn c.process s.mem (c.sp+112) r = some canonical ∧
      (registerReply c s r result).memory = canonical.memory ∧
      (registerReply c s r result).value.truncate 32 = canonical.value.truncate 32 := by
  have word := result.low
  cases r <;> refine ⟨_,rfl,rfl,?_⟩ <;> exact (Option.some.inj word).symm

def checkReceipt (c : Context) (s : State) : Registration origin due → Prop
  | .systemError err _ => (s.readReg .W32 .x0).getLsbD 31 = true ∧
    s.mem.read32 c.process.errnoAddress = err.toBitVec
  | .receiptError err _ => (s.readReg .W32 .x0).getLsbD 31 = false ∧
    s.mem.read64 (c.sp + 128) = err.toBitVec.zeroExtend 64
  | .queued .. | .active .. => (s.readReg .W32 .x0).getLsbD 31 = false ∧
    s.mem.read64 (c.sp + 128) = 0

theorem receipt_value (m : Memory) (sp : Address) (v : Address) :
    (registrationBytes (registrationReceipt v) m (sp+112)).read64 (sp+128) = v := by
  have addr : sp+128 = sp+112+16 := by rw [BitVec.add_assoc]; rfl
  rw [addr,read_receipt_data]; rfl

theorem check_receipt (r : Registration origin due) (result : RegisterOutput r)
    (val : t.readReg64 .x0 = result.value) (mem : t.mem = registerMemory c s.mem r) :
    checkReceipt c t r := by
  have low : t.readReg .W32 .x0 = (result.value.truncate 32).zeroExtend 64 := by rw [← val]; rfl
  have word := result.low
  cases r <;> constructor
  all_goals first
    | (rw [low,← Option.some.inj word]; decide)
    | (rw [mem,registerMemory,read_errno_write])
    | (rw [mem,registerMemory,receipt_value])

theorem register_access (a : Area c) (x : Access c s.mem) (r : Registration origin due) :
    Access c (registerMemory c s.mem r) := by
  cases r with
  | systemError err _ => exact x.word err.toBitVec a.errno
  | receiptError err _ =>
    exact receipt_access x (a.frame.subspan 112 48 (by decide))
      (registrationReceipt (err.toBitVec.zeroExtend 64))
  | queued | active => exact receipt_access x (a.frame.subspan 112 48 (by decide)) (registrationReceipt 0)

theorem register_saved (a : Area c) (h : Active c s) (k : Active c t)
    (r : Registration origin due) (mem : t.mem = registerMemory c s.mem r) : SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro n fit
  rw [mem,h.stack]
  cases r with
  | systemError err _ =>
    apply same_word
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact word_outside _ _ (a.tls _ (by omega))
  | receiptError err _ => exact receipt_saved c.sp s.mem (registrationReceipt (err.toBitVec.zeroExtend 64)) n fit
  | queued | active => exact receipt_saved c.sp s.mem (registrationReceipt 0) n fit

theorem register_read (read : s.mem.canRead (c.sp+128) 8 = true) (r : Registration origin due) :
    (registerMemory c s.mem r).canRead (c.sp+128) 8 = true := by
  cases r with
  | systemError err _ => exact readable_word read _ _
  | receiptError err _ => exact (receipt_changes _ _ (registrationReceipt (err.toBitVec.zeroExtend 64))).readable _ _ read
  | queued | active => exact (receipt_changes _ _ (registrationReceipt 0)).readable _ _ read

end Timer

end Discv5.ShellReceive.MacOS.ARM64
