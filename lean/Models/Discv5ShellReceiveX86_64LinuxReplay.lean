import Models.Discv5ShellReceiveX86_64LinuxDecode
import Models.Discv5ShellNowX86_64Linux
import Proofs.Discv5ShellEndpointX86_64Fetch
import Reference.Discv5ShellReceive

namespace Discv5.ShellReceive.X86_64.Linux

open X86
open Discv5.Action.X86_64 (Access)

def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 offsets[i.val]!
def clockBase (base : Val) : Val := base - 0x2a0
def endpointBase (base : Val) : Val := base - 0x320
def ClockResume (base link : Val) : Prop := link = base + 31 ∨ link = base + 173
def endpointResume (base : Val) : Val := base + 262
def pollSite : Val := 137
def receiveSite : Val := 236
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def fetch (s : Cpu) (length : Nat) : List UInt8 :=
  (List.range length).map fun offset => UInt8.ofBitVec (s.mem.read (s.rip + BitVec.ofNat 64 offset))

structure PollCall where
  number : Val
  fds : Val
  count : Val
  timeout : Val
  signalMask : Val
  signalSetSize : Val
  descriptor : BitVec 32
  events : BitVec 16
  duration : Option (Val × Val)
  deriving DecidableEq

def pollCall (s : Cpu) : PollCall :=
  ⟨s.regs.rax, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.r10, s.regs.r8,
    (s.mem.readSize .d s.regs.rdi).truncate 32,
    (s.mem.readSize .w (s.regs.rdi + 4)).truncate 16,
    if s.regs.rdx = 0 then none
    else some (s.mem.readSize .q s.regs.rdx, s.mem.readSize .q (s.regs.rdx + 8))⟩

/-- The raw syscall may update both revents and the remaining timespec. -/
structure PollCompletion where
  reply : PollReply
  revents : Option (BitVec 16)
  residual : Option (Val × Val)
  savedFlags : Val

def PollCompletion.register (completion : PollCompletion) : Val :=
  match completion.reply with
  | .timedOut => 0
  | .signaled _ => 1
  | .failed errno => -(BitVec.ofNat 64 errno.toNat)

def PollCompletion.write (completion : PollCompletion) (s : Cpu) : Mem :=
  let m := completion.revents.elim s.mem fun bits =>
    s.mem.writeSize .w (s.regs.rdi + 6) (bits.zeroExtend 64)
  if s.regs.rdx = 0 then m else
    completion.residual.elim m fun (seconds, nanos) =>
      (m.writeSize .q s.regs.rdx seconds).writeSize .q (s.regs.rdx + 8) nanos

structure RecvCall where
  number : Val
  descriptor : Val
  buffer : Val
  capacity : Val
  flags : Val
  sender : Val
  lengthWord : Val
  senderCapacity : BitVec 32
  deriving DecidableEq

def recvCall (s : Cpu) : RecvCall :=
  ⟨s.regs.rax, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.r10, s.regs.r8, s.regs.r9,
    (s.mem.readSize .d s.regs.r9).truncate 32⟩

structure ReceiveCompletion where
  reply : ReceiveReply
  senderBytes : List (Fin senderCapacity × UInt8)
  reportedSenderLength : Option (BitVec 32)
  savedFlags : Val

def ReceiveCompletion.register (completion : ReceiveCompletion) : Val :=
  match completion.reply with
  | .transferred datagram => BitVec.ofNat 64 (min packetCapacity datagram.bytes.length)
  | .oversized _ => -90
  | .failed errno _ => -(BitVec.ofNat 64 errno.toNat)

def writeBytes (m : Mem) (pointer : Val) (bytes : List UInt8) : Mem :=
  (bytes.zipIdx).foldl (fun data (byte, i) => data.write (pointer + BitVec.ofNat 64 i) byte.toBitVec) m

def writePartial (m : Mem) (pointer : Val) (bytes : List (Fin n × UInt8)) : Mem :=
  bytes.foldl (fun data (i, byte) => data.write (pointer + BitVec.ofNat 64 i.val) byte.toBitVec) m

def ReceiveCompletion.write (completion : ReceiveCompletion) (s : Cpu) : Mem :=
  let payload :=
    match completion.reply with
    | .transferred datagram => writeBytes s.mem s.regs.rsi (datagram.bytes.take packetCapacity)
    | .oversized _ => s.mem
    | .failed _ writes => writePartial s.mem s.regs.rsi writes
  let addresses := writePartial payload s.regs.r8 completion.senderBytes
  completion.reportedSenderLength.elim addresses fun n => addresses.writeSize .d s.regs.r9 (n.zeroExtend 64)

def returnFromTrap (s : Cpu) (result savedFlags : Val) (mem : Mem) : Cpu :=
  {s with
    regs := {s.regs with rax := result, rcx := s.rip + 2, r11 := savedFlags}
    rip := s.rip + 2
    mem := mem}

open Discv5.ShellNow.X86_64.Linux (ClockCompletion)
open Discv5.ShellEndpoint.X86_64 (Completed)

inductive Observation
  | user (access : Access)
  | clock (access : Discv5.ShellNow.X86_64.Linux.Observation)
  | endpoint (access : Access)
  | poll (pc : Val) (call : PollCall)
  | recv (pc : Val) (call : RecvCall)

inductive Effect
  | clock (completion : ClockCompletion)
  | poll (call : PollCall) (completion : PollCompletion)
  | receive (call : RecvCall) (completion : ReceiveCompletion)

def observe (s : Cpu) (instr : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 instr.len
  match instr.op with
  | .bin .cmp size (.reg _) (.mem ea) | .mov size (.reg _) (.mem ea) =>
    ⟨s.rip, instr.len, some (ea.addr s next, size.bytes), none⟩
  | .mov size (.mem ea) _ =>
    ⟨s.rip, instr.len, none, some (ea.addr s next, size.bytes)⟩
  | .push .. | .call .. =>
    ⟨s.rip, instr.len, none, some (s.regs.rsp - 8, 8)⟩
  | .pop .. | .ret =>
    ⟨s.rip, instr.len, some (s.regs.rsp, 8), none⟩
  | .repstrop .rep .stos .b =>
    ⟨s.rip, instr.len, none, if s.regs.rcx = 0 then none else some (s.regs.rdi, 1)⟩
  | _ => ⟨s.rip, instr.len, none, none⟩

/-- Each step uses the fetched machine bytes. The child's entry is reached
through the real CALL. REP contributes one retirement per iteration. -/
inductive Replay (base stop originalSP : Val) : Cpu → List Observation → List Effect → Cpu → Prop where
  | done (s : Cpu) : Replay base stop originalSP s [] [] s
  | ordinary {s t u : Cpu} {trace : List Observation} {effects : List Effect}
      (i : Slot) (instr : Instr)
      (live : s.ms = none) (running : s.rip ≠ stop) (pc : s.rip = pcAt base i)
      (bytes : fetch s widths[i.val]! = bytesAt i)
      (decoded : decode (fetch s widths[i.val]!) = some (.user instr))
      (retired : step instr s = t)
      (tail : Replay base stop originalSP t trace effects u) :
      Replay base stop originalSP s (.user (observe s instr) :: trace) effects u
  | clock {s t u : Cpu} {trace : List Observation} {effects : List Effect}
      {clockTrace : List Discv5.ShellNow.X86_64.Linux.Observation}
      (completion : ClockCompletion)
      (pc : s.rip = clockBase base) (running : s.rip ≠ stop)
      (link : ClockResume base (Discv5.ShellNow.X86_64.Linux.continuation s))
      (stack : s.regs.rsp = originalSP - 224)
      (completed : Discv5.ShellNow.X86_64.Linux.Finished completion s t clockTrace)
      (tail : Replay base stop originalSP t trace effects u) :
      Replay base stop originalSP s (clockTrace.map .clock ++ trace) (.clock completion :: effects) u
  | endpoint {s t u : Cpu} {trace : List Observation} {effects : List Effect}
      {endpointTrace : List Access}
      (pc : s.rip = endpointBase base) (running : s.rip ≠ stop)
      (link : Discv5.ShellEndpoint.X86_64.continuation s = endpointResume base)
      (stack : s.regs.rsp = originalSP - 224)
      (completed : Completed .linux (endpointBase base) (endpointResume base) s endpointTrace t)
      (tail : Replay base stop originalSP t trace effects u) :
      Replay base stop originalSP s (endpointTrace.map .endpoint ++ trace) effects u
  | poll {s u : Cpu} {trace : List Observation} {effects : List Effect}
      (completion : PollCompletion) (live : s.ms = none) (running : s.rip ≠ stop)
      (pc : s.rip = base + pollSite) (bytes : fetch s 2 = [0x0f, 0x05])
      (number : s.regs.rax = 271)
      (tail : Replay base stop originalSP (returnFromTrap s completion.register completion.savedFlags
        (completion.write s)) trace effects u) :
      Replay base stop originalSP s (.poll s.rip (pollCall s) :: trace) (.poll (pollCall s) completion :: effects) u
  | recv {s u : Cpu} {trace : List Observation} {effects : List Effect}
      (completion : ReceiveCompletion) (live : s.ms = none) (running : s.rip ≠ stop)
      (pc : s.rip = base + receiveSite) (bytes : fetch s 2 = [0x0f, 0x05])
      (number : s.regs.rax = 45)
      (tail : Replay base stop originalSP (returnFromTrap s completion.register completion.savedFlags
        (completion.write s)) trace effects u) :
      Replay base stop originalSP s (.recv s.rip (recvCall s) :: trace) (.receive (recvCall s) completion :: effects) u

def Finished (s t : Cpu) (trace : List Observation) (effects : List Effect) : Prop :=
  Replay s.rip (continuation s) s.regs.rsp s trace effects t ∧ t.rip = continuation s

end Discv5.ShellReceive.X86_64.Linux
