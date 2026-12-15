import Proofs.Discv5ShellReceiveMacOSX86Lazy
import Proofs.Discv5ShellReceiveMacOSSelectCompletion
import Proofs.Discv5ShellReceiveMacOSSelectOwnership
import Models.Discv5ShellReceiveX86_64LinuxReplay

namespace Discv5.ShellReceive.MacOS.X86_64
open X86 Discv5.Baseline
open Discv5.ShellReceive (ReceiveRequest ReceiveReply PollRequest PollReply packetCapacity senderCapacity validError)
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellReceive.X86_64.Linux (writeBytes writePartial)

inductive Service where
  | cancellationState | openQueue | currentThread | armQueue | poll | allocateSet
  | select | errnoPointer | receive | releaseSet | closeQueue
  deriving DecidableEq

def Service.symbol : Service → String
  | .cancellationState => "_pthread_setcancelstate"
  | .openQueue => "_kqueue"
  | .currentThread => "_pthread_self"
  | .armQueue => "_kevent64"
  | .poll => "_poll"
  | .allocateSet => "_calloc"
  | .select => "_select$DARWIN_EXTSN"
  | .errnoPointer => "___error"
  | .receive => "_recvfrom"
  | .releaseSet => "_free"
  | .closeQueue => "_close$NOCANCEL"

def serviceAt : Nat → Option Service
  | 80 | 194 | 433 | 523 | 602 | 649 => some .cancellationState
  | 85 => some .openQueue
  | 105 => some .currentThread
  | 304 => some .armQueue
  | 383 | 719 => some .poll
  | 476 => some .allocateSet
  | 547 => some .select
  | 580 | 590 | 667 | 866 => some .errnoPointer
  | 783 => some .receive
  | 931 => some .releaseSet
  | 937 => some .closeQueue
  | _ => none

theorem services_exact : intelImages.all
    (fun i => (serviceAt i.callOffset).map Service.symbol == some i.symbol) = true := by decide +kernel

structure NativeVolatile where
  rcx : Val
  rdx : Val
  rsi : Val
  rdi : Val
  r8 : Val
  r9 : Val
  r10 : Val
  r11 : Val
  flags : Flags
  vectors : Xmms
  mxcsr : BitVec 32
  mmx : Mmxs

/-- System V native return reads the active CALL's save word. A tail-call
close uses the same return word as the shared cleanup helper. Native data
writes are supplied by the typed service boundary. -/
def nativeReturn (u : Cpu) (volatile : NativeVolatile) (value : Val) (memory : Mem) : Cpu :=
  {u with
    rip := u.mem.readSize .q u.regs.rsp
    regs := {u.regs with
      rax := value
      rcx := volatile.rcx
      rdx := volatile.rdx
      rsi := volatile.rsi
      rdi := volatile.rdi
      r8 := volatile.r8
      r9 := volatile.r9
      r10 := volatile.r10
      r11 := volatile.r11
      rsp := u.regs.rsp + 8}
    flags := {volatile.flags with df := u.flags.df}
    xmm := volatile.vectors
    mxcsr := (u.mxcsr &&& 0xffffffc0#32) ||| (volatile.mxcsr &&& 0x3f#32)
    mmx := volatile.mmx
    mem := memory}

theorem native_return_sysv (s : Cpu) (volatile : NativeVolatile) (value : Val) (memory : Mem) :
    let t := nativeReturn s volatile value memory
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.mem = memory ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = value ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.ms = s.ms := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive NativeRequest where
  | cancelState (state : UInt32) (oldPointer : Val)
  | queue
  | self
  | timer (fd : UInt32) (changes : Val) (count : UInt32) (events : Val)
      (eventCount : UInt32) (flags : UInt32) (timeout : Val)
  | poll (fds : Val) (count timeout : UInt32)
  | allocate (size bytes : Val)
  | select (width : UInt32) (readSet writeSet exceptSet timeout : Val)
  | errno
  | datagram (fd : UInt32) (bytes : Val) (capacity : Nat) (flags : UInt32)
      (sender senderLength : Val)
  | release (pointer : Val)
  | close (fd : UInt32)
  deriving DecidableEq

def request (service : Service) (state : Cpu) : NativeRequest :=
  let fd := UInt32.ofBitVec (state.regs.rdi.truncate 32)
  let rsi32 := UInt32.ofBitVec (state.regs.rsi.truncate 32)
  let rdx32 := UInt32.ofBitVec (state.regs.rdx.truncate 32)
  let rcx32 := UInt32.ofBitVec (state.regs.rcx.truncate 32)
  match service with
  | .cancellationState => .cancelState fd state.regs.rsi
  | .openQueue => .queue
  | .currentThread => .self
  | .armQueue => .timer fd state.regs.rsi rdx32 state.regs.rcx
      (UInt32.ofBitVec (state.regs.r8.truncate 32))
      (UInt32.ofBitVec (state.regs.r9.truncate 32))
      (state.mem.readSize .q (state.regs.rsp + 8))
  | .poll => .poll state.regs.rdi rsi32 rdx32
  | .allocateSet => .allocate state.regs.rdi state.regs.rsi
  | .select => .select fd state.regs.rsi state.regs.rdx state.regs.rcx state.regs.r8
  | .errnoPointer => .errno
  | .receive => .datagram fd state.regs.rsi state.regs.rdx.toNat rcx32 state.regs.r8 state.regs.r9
  | .releaseSet => .release state.regs.rdi
  | .closeQueue => .close fd

structure NativeReceive (req : ReceiveRequest) where
  reply : ReceiveReply
  accepted : reply.Valid .macos req
  senderBytes : List (Fin senderCapacity × UInt8)
  returnedLength : Option UInt32

def NativeReceive.memory {req : ReceiveRequest} (reply : NativeReceive req)
    (s : Cpu) : Mem :=
  let payload := match reply.reply with
    | .transferred packet => writeBytes s.mem s.regs.rsi (packet.bytes.take req.capacity)
    | .failed _ touched => writePartial s.mem s.regs.rsi touched
    | .oversized _ => s.mem
  let sender := writePartial payload s.regs.r8 reply.senderBytes
  match reply.returnedLength with
  | some size => sender.writeSize .d s.regs.r9 (size.toBitVec.zeroExtend 64)
  | none => sender

def NativeReceive.value {req : ReceiveRequest} (reply : NativeReceive req) : Val :=
  match reply.reply with
  | .transferred packet => BitVec.ofNat 64 (min req.capacity packet.bytes.length)
  | .failed .. | .oversized .. => -1

theorem native_receive_empty {req : ReceiveRequest} (reply : NativeReceive req)
    (packet : Discv5.ShellReceive.Datagram) (result : reply.reply = .transferred packet)
    (empty : packet.bytes = []) : reply.value = 0 := by
  simp [NativeReceive.value, result, empty]

end Discv5.ShellReceive.MacOS.X86_64
