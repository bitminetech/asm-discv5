import Proofs.Discv5ShellReceiveMacOSX86NativePoll
import Proofs.Discv5ShellReceiveMacOSX86SelectCopyout
import Proofs.Discv5ShellReceiveMacOSX86Sender
import Proofs.Discv5ShellReceiveMacOSRegistration

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive (ReceiveRequest ReceiveReply validError)

structure ProcessView where
  thread : Val
  errnoAddress : Val

def setErrno (process : ProcessView) (memory : Mem) (errno : UInt32) : Mem :=
  memory.writeSize .d process.errnoAddress (errno.toBitVec.zeroExtend 64)

def Kevent64Receipt.store (event : Kevent64Receipt) (m : Mem) (out : Val) : Mem :=
  let m := m.writeSize .q out event.ident
  let m := m.writeSize .w (out + 8) (event.filter.zeroExtend 64)
  let m := m.writeSize .w (out + 10) (event.flags.zeroExtend 64)
  let m := m.writeSize .d (out + 12) (event.fflags.zeroExtend 64)
  let m := m.writeSize .q (out + 16) event.data
  let m := m.writeSize .q (out + 24) event.userData
  let m := m.writeSize .q (out + 32) event.ext0
  m.writeSize .q (out + 40) event.ext1

structure Return where
  value : Val
  memory : Mem

def ordinaryReturn (process : ProcessView) (memory : Mem) (value : Val)
    (error : Option UInt32 := none) : Return :=
  ⟨value, error.elim memory (setErrno process memory)⟩

def registrationReturn (process : ProcessView) (memory : Mem) (out : Val)
    (completed : Registration origin due) : Option Return :=
  match completed with
  | .systemError errno _ => some (ordinaryReturn process memory 0xffffffff (some errno))
  | .queued .. | .active .. | .receiptError .. =>
    completed.copyout.map fun receipt => ⟨1, Kevent64Receipt.store receipt memory out⟩

def pairPollReturn (process : ProcessView) (memory : Mem) (fds : Val)
    (completed : PairPollResult due origin) : Option Return :=
  match completed with
  | .error errno _ => some (ordinaryReturn process memory 0xffffffff (some errno))
  | .pending | .canceled => none
  | .socket .. | .elapsed .. | .unreliableQueue .. =>
    completed.words.bind fun (socket, queue) =>
      completed.result.map fun count => ⟨count, writePairPoll memory fds socket queue⟩

def selectReturn (process : ProcessView) (memory : Mem) (bitmap : Val) (socket queue : Nat)
    (completed : SelectCompletion due origin) : Option Return :=
  let size := 4 * selectWords socket queue
  let emit := fun (s q : Bool) =>
    some (⟨readyDescriptorCount (if s then 1 else 0) (if q then 1 else 0),
      copyOut bitmap (selectByte socket queue s q) size memory⟩ : Return)
  match completed with
  | .allocationError .. | .pending | .canceled => none
  | .error errno _ => some (ordinaryReturn process memory 0xffffffff (some errno))
  | .socket timer => emit true timer
  | .queue .. => emit false true

def receiveReturn (process : ProcessView) (cpu : Cpu) (completed : NativeReceive req) : Return :=
  let error := match completed.reply with
    | .failed errno _ => some errno
    | _ => none
  ordinaryReturn process (completed.memory cpu) completed.value error

def setCancelReturn (process : ProcessView) (memory : Mem) (oldPointer : Val) (old : UInt32) : Return :=
  let result := if oldPointer = 0 then memory else memory.writeSize .d oldPointer (old.toBitVec.zeroExtend 64)
  ordinaryReturn process result 0

def allocateSetReturn (process : ProcessView) (memory : Mem) (allocation : Option Val)
    (size : Nat) (errno : UInt32) : Return :=
  match allocation with
  | none => ordinaryReturn process memory 0 (some errno)
  | some address => ordinaryReturn process (copyOut address (fun _ => 0) size memory) address

def resume (cpu : Cpu) (scratch : NativeVolatile) (returned : Return) : Cpu :=
  nativeReturn cpu scratch returned.value returned.memory

theorem select_return_nonzero (process : ProcessView) (memory : Mem) (bitmap : Val)
    (socket queue : Nat) (native : SelectCompletion due origin) (r : Return)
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

theorem pair_return_commits_flags (process : ProcessView) (memory : Mem) (fds : Val)
    (native : PairPollResult due origin) (socket queue : BitVec 16) (r : Return)
    (words : native.words = some (socket, queue))
    (returned : pairPollReturn process memory fds native = some r) :
    r.memory.readSize .w (fds + 6) = socket.zeroExtend 64 ∧
      r.memory.readSize .w (fds + 14) = queue.zeroExtend 64 := by
  have effect : r.memory = writePairPoll memory fds socket queue := by
    cases native <;> simp [PairPollResult.words] at words
    case socket flags queueFlags ready =>
      obtain ⟨rfl, rfl⟩ := words
      cases returned
      rfl
    case elapsed tick ordered activated =>
      obtain ⟨rfl, rfl⟩ := words
      cases returned
      rfl
    case unreliableQueue flags nonzero notReadable =>
      obtain ⟨rfl, rfl⟩ := words
      cases returned
      rfl
  rw [effect]
  exact pair_poll_written_words memory fds socket queue

end Discv5.ShellReceive.MacOS.X86_64
