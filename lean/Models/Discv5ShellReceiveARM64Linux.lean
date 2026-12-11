import Models.Discv5ShellReceiveARM64LinuxImage
import Requirements.Discv5ShellNowARM64Linux
import Proofs.Discv5ShellEndpointARM64Fetch
import Reference.Discv5ShellReceiveLinuxWait

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)

abbrev Slot := Fin 87

def pcAt (base : Address) (slot : Slot) : Address := base + BitVec.ofNat 64 (slot.val * 4)
def clockBase (base : Address) : Address := base - 0x2c0
def endpointBase (base : Address) : Address := base - 0x350
def continuation (s : State) : Address := s.readReg64 .lr
def clockLink (base link : Address) : Prop := link = base + 36 ∨ link = base + 148
def endpointLink (base : Address) : Address := base + 240

def pollSlot : Slot := 30
def receiveSlot : Slot := 53

def program (base : Address) (boundary : State → State) : Program :=
  Program.ofWords base words [] boundary

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Slot, let pc := pcAt base i
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]!

def decoded (i : Slot) : Option Instr := decode words[i.val]!

theorem decode_all : ∀ i : Slot, (decoded i).isSome = true := by decide +kernel

theorem syscall_sites : ∀ i : Slot, decoded i = some (.system false 0) →
    i = pollSlot ∨ i = receiveSlot := by decide +kernel

theorem fetch_word {base : Address} {mem : Memory} (loaded : ImageLoaded base mem)
    (i : Slot) (boundary : State → State) :
    (program base boundary).fetchMem mem (pcAt base i) = decoded i := by
  obtain ⟨aligned, exec, word⟩ := loaded i
  have absent : (program base boundary).externAt? (pcAt base i) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, word, decoded]

structure PollCall where
  number : Address
  fds : Address
  count : Address
  timeout : Address
  signalMask : Address
  signalSetSize : Address
  descriptor : BitVec 32
  events : BitVec 16
  duration : Option (Address × Address)
  deriving DecidableEq

def pollCall (s : State) : PollCall :=
  let p := s.readReg64 .x0
  let timeout := s.readReg64 .x2
  ⟨s.readReg64 (.gpr 8), p, s.readReg64 .x1, timeout, s.readReg64 (.gpr 3), s.readReg64 (.gpr 4),
    s.mem.read32 p, s.mem.read16 (p + 4),
    if timeout = 0 then none else some (s.mem.read64 timeout, s.mem.read64 (timeout + 8))⟩

structure PollCompletion where
  reply : PollReply
  revents : Option (BitVec 16)
  residual : Option (Address × Address)

def PollCompletion.result (completion : PollCompletion) : Address :=
  match completion.reply with
  | .timedOut => 0
  | .signaled _ => 1
  | .failed errno => -(BitVec.ofNat 64 errno.toNat)

def PollCompletion.memory (completion : PollCompletion) (s : State) : Memory :=
  let m := completion.revents.elim s.mem fun bits =>
    s.mem.write16 (s.readReg64 .x0 + 6) bits
  let timeout := s.readReg64 .x2
  if timeout = 0 then m else
    completion.residual.elim m fun (seconds, nanos) =>
      (m.write64 timeout seconds).write64 (timeout + 8) nanos

structure ReceiveCall where
  number : Address
  descriptor : Address
  buffer : Address
  capacity : Address
  flags : Address
  sender : Address
  lengthWord : Address
  senderCapacity : BitVec 32
  deriving DecidableEq

def receiveCall (s : State) : ReceiveCall :=
  let length := s.readReg64 (.gpr 5)
  ⟨s.readReg64 (.gpr 8), s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.readReg64 (.gpr 3),
    s.readReg64 (.gpr 4), length, s.mem.read32 length⟩

structure ReceiveCompletion where
  reply : ReceiveReply
  senderBytes : List (Fin senderCapacity × UInt8)
  senderLength : Option (BitVec 32)

def ReceiveCompletion.result (completion : ReceiveCompletion) : Address :=
  match completion.reply with
  | .transferred datagram => BitVec.ofNat 64 (min packetCapacity datagram.bytes.length)
  | .oversized _ => -90
  | .failed errno _ => -(BitVec.ofNat 64 errno.toNat)

def writePartial (mem : Memory) (base : Address) (bytes : List (Fin capacity × UInt8)) : Memory :=
  bytes.foldl (fun m (i, byte) => m.write8 (base + BitVec.ofNat 64 i.val) byte.toBitVec) mem

def ReceiveCompletion.memory (completion : ReceiveCompletion) (s : State) : Memory :=
  let buffer := s.readReg64 .x1
  let payload :=
    match completion.reply with
    | .transferred data =>
      ((data.bytes.take packetCapacity).zipIdx).foldl
        (fun m (byte, i) => m.write8 (buffer + BitVec.ofNat 64 i) byte.toBitVec) s.mem
    | .oversized _ => s.mem
    | .failed _ writes => writePartial s.mem buffer writes
  let sender := writePartial payload (s.readReg64 (.gpr 4)) completion.senderBytes
  completion.senderLength.elim sender fun n => sender.write32 (s.readReg64 (.gpr 5)) n

def returnFromTrap (s : State) (result : Address) (mem : Memory) : State :=
  ((s.setMem mem).writeReg64 .x0 result).advancePC

end Discv5.ShellReceive.ARM64.Linux
