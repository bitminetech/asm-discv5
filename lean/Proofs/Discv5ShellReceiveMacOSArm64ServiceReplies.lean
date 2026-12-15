import Proofs.Discv5ShellReceiveMacOSArm64Native
import Proofs.Discv5ShellReceiveMacOSX86ServiceReplies

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOS.X86_64
  (ProcessView PairPollResult NativeReceive readyDescriptorCount selectByte)

structure ServiceReturn where
  value : Address
  memory : Memory

def ordinaryReturn (process : ProcessView) (memory : Memory) (value : Address)
    (error : Option UInt32 := none) : ServiceReturn :=
  ⟨value, error.elim memory (fun errno => memory.write32 process.errnoAddress errno.toBitVec)⟩

def registrationBytes (receipt : Kevent64Receipt) (memory : Memory) (out : Address) : Memory :=
  let m := memory.write64 out receipt.ident
  let m := m.write16 (out + 8) receipt.filter
  let m := m.write16 (out + 10) receipt.flags
  let m := m.write32 (out + 12) receipt.fflags
  let m := m.write64 (out + 16) receipt.data
  let m := m.write64 (out + 24) receipt.userData
  let m := m.write64 (out + 32) receipt.ext0
  m.write64 (out + 40) receipt.ext1

def registrationReturn (process : ProcessView) (memory : Memory) (out : Address)
    (completed : Registration origin due) : Option ServiceReturn :=
  match completed with
  | .systemError errno _ => some (ordinaryReturn process memory 0xffffffff (some errno))
  | .queued .. | .active .. | .receiptError .. =>
    completed.copyout.map fun receipt => ⟨1, registrationBytes receipt memory out⟩

def pairPollReturn (process : ProcessView) (memory : Memory) (fds : Address)
    (completed : PairPollResult due origin) : Option ServiceReturn :=
  match completed with
  | .error errno _ => some (ordinaryReturn process memory 0xffffffff (some errno))
  | .pending | .canceled => none
  | .socket .. | .elapsed .. | .unreliableQueue .. =>
    completed.words.bind fun (socket, queue) =>
      completed.result.map fun count => ⟨count,
        (memory.write16 (fds + 6) socket).write16 (fds + 14) queue⟩

def selectReturn (process : ProcessView) (memory : Memory) (bitmap : Address) (socket queue : Nat)
    (completed : SelectCompletion due origin) : Option ServiceReturn :=
  let emit := fun (s q : Bool) =>
    let bytes := (List.range (4 * selectWords socket queue)).map (selectByte socket queue s q)
    some (⟨readyDescriptorCount (if s then 1 else 0) (if q then 1 else 0),
      memory.writeBytes bitmap bytes⟩ : ServiceReturn)
  match completed with
  | .allocationError .. | .pending | .canceled => none
  | .error errno _ => some (ordinaryReturn process memory 0xffffffff (some errno))
  | .socket timer => emit true timer
  | .queue .. => emit false true

def partialWrite {n : Nat} (memory : Memory) (address : Address)
    (bytes : List (Fin n × UInt8)) : Memory :=
  bytes.foldl (fun m (i, byte) => m.write8 (address + BitVec.ofNat 64 i.val) byte.toBitVec) memory

def receiveReturn (process : ProcessView) (s : State) (completed : NativeReceive req) : ServiceReturn :=
  let dest := s.readReg64 .x1
  let payload := match completed.reply with
    | .transferred packet =>
      s.mem.writeBytes dest ((packet.bytes.take req.capacity).map UInt8.toBitVec)
    | .failed _ touched => partialWrite s.mem dest touched
    | .oversized _ => s.mem
  let sender := partialWrite payload (s.readReg64 (.gpr 4)) completed.senderBytes
  let memory := completed.returnedLength.elim sender
    (fun size => sender.write32 (s.readReg64 (.gpr 5)) size.toBitVec)
  let error := match completed.reply with
    | .failed errno _ => some errno
    | _ => none
  ordinaryReturn process memory completed.value error

def setCancelReturn (process : ProcessView) (memory : Memory) (oldPointer : Address)
    (old : UInt32) : ServiceReturn :=
  let result := if oldPointer = 0 then memory else memory.write32 oldPointer old.toBitVec
  ordinaryReturn process result 0

def allocateSetReturn (process : ProcessView) (memory : Memory) (allocation : Option Address)
    (size : Nat) (errno : UInt32) : ServiceReturn :=
  match allocation with
  | none => ordinaryReturn process memory 0 (some errno)
  | some address => ordinaryReturn process (memory.writeBytes address (List.replicate size 0)) address

def timebaseReturn (memory : Memory) (output : Address) (numerator denominator : BitVec 32) :
    ServiceReturn :=
  ⟨0, (memory.write32 output numerator).write32 (output + 4) denominator⟩

def resume (s : State) (abi : ABICompletion) (returned : ServiceReturn) : State :=
  nativeReturn {abi with value := returned.value} s returned.memory

theorem select_return_nonzero (process : ProcessView) (memory : Memory) (bitmap : Address)
    (socket queue : Nat) (native : SelectCompletion due origin) (r : ServiceReturn)
    (returned : selectReturn process memory bitmap socket queue native = some r)
    (ok : r.value ≠ 0xffffffff#64) :
    r.value = 1 ∨ r.value = 2 := by
  cases native with
  | socket timer =>
    cases timer <;> cases returned
    · exact Or.inl rfl
    · exact Or.inr rfl
  | queue => cases returned; exact Or.inl rfl
  | error => cases returned; exact False.elim (ok rfl)
  | allocationError | pending | canceled => cases returned

end Discv5.ShellReceive.MacOS.ARM64
