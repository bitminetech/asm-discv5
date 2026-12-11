import Models.Discv5ShellReceiveRISCV64LinuxImage
import Requirements.Discv5ShellNowLinuxRISCV64
import Requirements.Discv5ShellEndpointLinuxRISCV64
import Reference.Discv5ShellReceiveLinuxWait

noncomputable section

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion pc sp link userEnvCall)

def clockBase (base : Address) : Address := base - 576
def endpointBase (base : Address) : Address := base - 720
def code (s : Machine) : Region := ⟨pc s, executableExtent⟩
def clockCode (s : Machine) : Region := ⟨clockBase (pc s), 52⟩
def endpointCode (s : Machine) : Region := ⟨endpointBase (pc s), 140⟩
def frame (s : Machine) : Region := ⟨sp s - 240, 240⟩

def readGPR (s : Machine) (reg : regidx) : Address :=
  match (rX_bits reg).run s with
  | .ok word _ => word
  | .error _ _ => 0

def context (s : Machine) : Region := ⟨(s.regs.get? .x10).getD 0, 64⟩
def deadlineWord (s : Machine) : Region := ⟨(s.regs.get? .x11).getD 0, 8⟩
def eventStorage (s : Machine) : Region := ⟨(s.regs.get? .x12).getD 0, eventCapacity⟩

def executableRegions (s : Machine) : List Region := [code s, clockCode s, endpointCode s]
def readableRegions (s : Machine) : List Region := [frame s, context s, deadlineWord s]
def writableRegions (s : Machine) : List Region := [frame s, eventStorage s]

def inRegions (regions : List Region) (a : Address) : Prop :=
  ∃ region ∈ regions, region.Contains a

structure Placement where
  mapping : LinuxMapping
  backing : Address → Address
  ordinary : Address → Prop
  writable : Address → Prop

def memoryView (place : Placement) (s : Machine) : LinuxMapping :=
  {place.mapping with byteAt := fun a => s.mem[(place.backing a).toNat]?.getD 0}

def readLoan (place : Placement) (owner : Machine) (a : Address) (n : Nat) : Prop :=
  ∀ i < n, let b := a + BitVec.ofNat 64 i
    inRegions (readableRegions owner) b ∧ place.mapping.readable b ∧ place.ordinary (place.backing b)

def writeLoan (place : Placement) (owner : Machine) (a : Address) (n : Nat) : Prop :=
  ∀ i < n, let b := a + BitVec.ofNat 64 i
    inRegions (writableRegions owner) b ∧ place.writable b ∧ place.ordinary (place.backing b)

def executeScalar : instruction → SailM ExecutionResult
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .JAL (imm, dst) => execute_JAL imm dst
  | .REM (rhs, lhs, dst, unsigned) => execute_REM rhs lhs dst unsigned
  | i => Discv5.ShellNow.LinuxRISCV64.executeScalar i

def executeDecoded (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def prepare (width : Nat) (i : instruction) : SailM ExecutionResult := do
  let before ← get_arch_pc ()
  set_next_pc (before + BitVec.ofNat 64 width)
  executeDecoded i

def retire (width : Nat) (i : instruction) : SailM Bool := do
  match ← prepare width i with
  | .Retire_Success () => tick_pc (); pure true
  | _ => pure false

def accesses (i : instruction) (s : Machine) : Option (Address × Nat) × Option (Address × Nat) :=
  match i with
  | .LOAD (imm, base, _, _, width) => (some (readGPR s base + imm.signExtend 64, width), none)
  | .STORE (imm, _, base, width) => (none, some (readGPR s base + imm.signExtend 64, width))
  | _ => (none, none)

def operands (i : instruction) (s : Machine) : Option (Address × Address) :=
  match i with
  | .DIV (rhs, lhs, _, _) | .REM (rhs, lhs, _, _) | .MUL (rhs, lhs, _, _) =>
    some (readGPR s lhs, readGPR s rhs)
  | _ => none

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

def pollCall (place : Placement) (s : Machine) : PollCall :=
  let addr := readGPR s (r 10)
  let timer := readGPR s (r 12)
  let ram := memoryView place s
  ⟨readGPR s (r 17), addr, readGPR s (r 11), timer, readGPR s (r 13), readGPR s (r 14),
    mappedBytes ram addr 4, mappedBytes ram (addr + 4) 2,
    if timer = 0 then none else some (mappedBytes ram timer 8, mappedBytes ram (timer + 8) 8)⟩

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

def receiveCall (place : Placement) (s : Machine) : ReceiveCall :=
  let n := readGPR s (r 15)
  ⟨readGPR s (r 17), readGPR s (r 10), readGPR s (r 11), readGPR s (r 12), readGPR s (r 13),
    readGPR s (r 14), n, mappedBytes (memoryView place s) n 4⟩

structure PollCompletion where
  reply : PollReply
  revents : Option (BitVec 16)
  residual : Option (Address × Address)

structure ReceiveCompletion where
  reply : ReceiveReply
  senderBytes : List (Fin senderCapacity × UInt8)
  senderLength : Option (BitVec 32)

def rawPoll (c : PollCompletion) : Address :=
  match c.reply with
  | .timedOut => 0
  | .signaled _ => 1
  | .failed errno => -(BitVec.ofNat 64 errno.toNat)

def rawReceive (c : ReceiveCompletion) : Address :=
  match c.reply with
  | .transferred dg => BitVec.ofNat 64 (min packetCapacity dg.bytes.length)
  | .oversized _ => -90
  | .failed errno _ => -(BitVec.ofNat 64 errno.toNat)

abbrev RAM := Std.ExtHashMap Nat (BitVec 8)

def storeByte (place : Placement) (m : RAM) (a : Address) (b : BitVec 8) : RAM :=
  m.insert (place.backing a).toNat b

def storeWord (place : Placement) (m : RAM) (a : Address) (n : Nat) (v : BitVec (8 * n)) : RAM :=
  (List.range n).foldl (fun current i =>
    storeByte place current (a + BitVec.ofNat 64 i) (v.extractLsb' (8 * i) 8)) m

def storePartial (place : Placement) (m : RAM) (a : Address) {n : Nat}
    (bytes : List (Fin n × UInt8)) : RAM :=
  bytes.foldl (fun current (i, b) => storeByte place current (a + BitVec.ofNat 64 i.val) b.toBitVec) m

def pollMemory (place : Placement) (s : Machine) (c : PollCompletion) : RAM :=
  let fd := readGPR s (r 10)
  let timer := readGPR s (r 12)
  let withRevents := c.revents.elim s.mem (fun bits => storeWord place s.mem (fd + 6) 2 bits)
  if timer = 0 then withRevents else
    c.residual.elim withRevents fun (sec, ns) =>
      storeWord place (storeWord place withRevents timer 8 sec) (timer + 8) 8 ns

def receiveMemory (place : Placement) (s : Machine) (c : ReceiveCompletion) : RAM :=
  let buffer := readGPR s (r 11)
  let payload := match c.reply with
    | .transferred dg =>
      ((dg.bytes.take packetCapacity).zipIdx).foldl (fun m (byte,i) =>
        storeByte place m (buffer + BitVec.ofNat 64 i) byte.toBitVec) s.mem
    | .oversized _ => s.mem
    | .failed _ bytes => storePartial place s.mem buffer bytes
  let sender := storePartial place payload (readGPR s (r 14)) c.senderBytes
  c.senderLength.elim sender (fun n => storeWord place sender (readGPR s (r 15)) 4 n)

def complete (trapped : Machine) (resume result : Address) (memory : RAM) : Machine :=
  put (put (put {trapped with mem := memory} .x10 result) .nextPC resume) .PC resume

abbrev ClockObservation := Discv5.ShellNow.LinuxRISCV64.Observation
abbrev EndpointObservation := Discv5.ShellEndpoint.LinuxRISCV64.Observation

inductive Observation
  | user (pc : Address) (fetches : List (Address × Nat)) (read write : Option (Address × Nat))
      (arithmetic : Option (Address × Address))
  | clock (event : ClockObservation)
  | endpoint (event : EndpointObservation)
  | poll (pc : Address) (fetches : List (Address × Nat)) (call : PollCall)
  | receive (pc : Address) (fetches : List (Address × Nat)) (call : ReceiveCall)

inductive Effect
  | clock (completion : ClockCompletion)
  | poll (call : PollCall) (completion : PollCompletion)
  | receive (call : ReceiveCall) (completion : ReceiveCompletion)

inductive NativeInput
  | clock (completion : ClockCompletion)
  | poll (completion : PollCompletion)
  | receive (completion : ReceiveCompletion)

def Effect.input : Effect → NativeInput
  | .clock c => .clock c
  | .poll _ c => .poll c
  | .receive _ c => .receive c

def currentAt (owner s : Machine) (i : Site) : Prop :=
  i ∈ sites ∧ s.regs.get? .PC = some (pc owner + BitVec.ofNat 64 i.offset) ∧ pc s ≠ link owner ∧
    (fetch ()).run s = .ok i.encoding.fetchResult s ∧
    i.encoding.decode.run s = .ok i.instr s

def userLoan (place : Placement) (owner s : Machine) (i : Site) : Prop :=
  ((accesses i.scalar s).1.elim True (fun (a, n) => readLoan place owner a n)) ∧
  ((accesses i.scalar s).2.elim True (fun (a, n) => writeLoan place owner a n))

def pollLoan (place : Placement) (owner : Machine) (call : PollCall) : Prop :=
  readLoan place owner call.fds 6 ∧ writeLoan place owner (call.fds + 6) 2 ∧
  (call.timeout ≠ 0 → readLoan place owner call.timeout 16 ∧ writeLoan place owner call.timeout 16)

def receiveLoan (place : Placement) (owner : Machine) (call : ReceiveCall) : Prop :=
  writeLoan place owner call.buffer packetCapacity ∧ writeLoan place owner call.sender senderCapacity ∧
  readLoan place owner call.lengthWord 4 ∧ writeLoan place owner call.lengthWord 4 ∧
  call.buffer = (eventStorage owner).base + 56

def clockPlacement (place : Placement) (s : Machine) : Discv5.ShellNow.LinuxRISCV64.Placement :=
  ⟨memoryView place s, place.backing, place.ordinary, place.mapping.readable, place.writable⟩

def endpointPlacement (place : Placement) (s : Machine) : Discv5.ShellEndpoint.LinuxRISCV64.Placement :=
  ⟨memoryView place s, place.backing, place.ordinary, place.writable⟩

def clockLink (owner s : Machine) : Prop :=
  link s = pc owner + BitVec.ofNat 64 (firstClockCall + 4) ∨
  link s = pc owner + BitVec.ofNat 64 (confirmClockCall + 4)

inductive Replay (place : Placement) (owner : Machine) :
    Machine → List Observation → List Effect → Machine → Prop
  | done (s : Machine) : Replay place owner s [] [] s
  | ordinary {s t final trace effects} (i : Site) (actual : currentAt owner s i)
      (notTrap : i.instr ≠ .ECALL ()) (granted : userLoan place owner s i)
      (step : (retire i.encoding.width i.instr).run s = .ok true t)
      (later : Replay place owner t trace effects final) :
      Replay place owner s
        (.user (pc s) (granulesAt (pc s) i.encoding) (accesses i.scalar s).1 (accesses i.scalar s).2
          (operands i.scalar s) :: trace) effects final
  | clock {s t final trace effects calls}
      (c : ClockCompletion) (childPlace : Discv5.ShellNow.LinuxRISCV64.Placement)
      (linked : childPlace = clockPlacement place s)
      (start : pc s = clockBase (pc owner)) (live : pc s ≠ link owner)
      (returnPC : clockLink owner s) (stack : sp s = sp owner - 224)
      (checked : Discv5.ShellNow.LinuxRISCV64.Entry childPlace s)
      (child : Discv5.ShellNow.LinuxRISCV64.finished childPlace c s t calls)
      (later : Replay place owner t trace effects final) :
      Replay place owner s (calls.map .clock ++ trace) (.clock c :: effects) final
  | endpoint {s t final trace effects calls}
      (childPlace : Discv5.ShellEndpoint.LinuxRISCV64.Placement)
      (linked : childPlace = endpointPlacement place s)
      (start : pc s = endpointBase (pc owner)) (live : pc s ≠ link owner)
      (returnPC : link s = pc owner + BitVec.ofNat 64 (endpointCall + 4))
      (checked : Discv5.ShellEndpoint.LinuxRISCV64.Entry childPlace s)
      (source : readLoan place owner (readGPR s (r 10)) 24)
      (target : writeLoan place owner (readGPR s (r 11)) 32)
      (child : Discv5.ShellEndpoint.LinuxRISCV64.Completed s t calls)
      (later : Replay place owner t trace effects final) :
      Replay place owner s (calls.map .endpoint ++ trace) effects final
  | poll {s trapped final trace effects} (i : Site) (actual : currentAt owner s i)
      (site : i.offset = pollOffset) (isTrap : i.instr = .ECALL ())
      (grant : pollLoan place owner (pollCall place s))
      (call : (pollCall place s).number = 73)
      (trap : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (pc s)) trapped)
      (c : PollCompletion)
      (later : Replay place owner (complete trapped (pc s + 4) (rawPoll c) (pollMemory place s c))
        trace effects final) :
      Replay place owner s (.poll (pc s) (granulesAt (pc s) i.encoding) (pollCall place s) :: trace)
        (.poll (pollCall place s) c :: effects) final
  | receive {s trapped final trace effects} (i : Site) (actual : currentAt owner s i)
      (site : i.offset = receiveOffset) (isTrap : i.instr = .ECALL ())
      (grant : receiveLoan place owner (receiveCall place s))
      (call : (receiveCall place s).number = 207) (flags : (receiveCall place s).flags = 64)
      (trap : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (pc s)) trapped)
      (c : ReceiveCompletion)
      (later : Replay place owner (complete trapped (pc s + 4) (rawReceive c) (receiveMemory place s c))
        trace effects final) :
      Replay place owner s (.receive (pc s) (granulesAt (pc s) i.encoding) (receiveCall place s) :: trace)
        (.receive (receiveCall place s) c :: effects) final

end Discv5.ShellReceive.RISCV64.Linux
