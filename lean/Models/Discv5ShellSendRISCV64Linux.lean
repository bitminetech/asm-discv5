import Models.Discv5ShellSendRISCV64LinuxImage
import Models.Discv5ShellNowLinuxRISCV64Boundary
import Requirements.Discv5ShellSockaddrRISCV64Linux
import Reference.Discv5ShellSend

noncomputable section

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link userEnvCall)

abbrev Child := Discv5.ShellSockaddr.RISCV64.Linux.Observation

def childBase (base : Address) : Address := base - 720#64
def childReturn (base : Address) : Address := base + 62#64
def sendPC (base : Address) : Address := base + 88#64

def code (base : Address) : Region := ⟨base, 132⟩
def frame (s : Machine) : Region := ⟨sp s - 192#64, 192⟩
def contextAddress (s : Machine) : Address := (s.regs.get? .x10).getD 0
def actionAddress (s : Machine) : Address := (s.regs.get? .x11).getD 0
def eventAddress (s : Machine) : Address := (s.regs.get? .x12).getD 0

def context (s : Machine) : Region := ⟨contextAddress s, 64⟩
def actionStorage (s : Machine) : Action → Region
  | .other _ => ⟨actionAddress s, 16⟩
  | .send _ payload => ⟨actionAddress s, 56 + payload.length⟩
def eventStorage (s : Machine) : Region := ⟨eventAddress s, 24⟩

def executeScalar : instruction → SailM ExecutionResult
  | .STORE (offset, source, dest, width) => execute_STORE offset source dest width
  | .JAL (offset, dest) => execute_JAL offset dest
  | instruction => Discv5.ShellNow.LinuxRISCV64.executeScalar instruction

def executeNative (instruction : instruction) : SailM ExecutionResult :=
  match expand instruction with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar instruction

def prepare (width : Nat) (instruction : instruction) : SailM ExecutionResult := do
  let before ← get_arch_pc ()
  set_next_pc (before + BitVec.ofNat 64 width)
  executeNative instruction

def retire (width : Nat) (instruction : instruction) : SailM Bool := do
  match ← prepare width instruction with
  | .Retire_Success () => tick_pc (); pure true
  | _ => pure false

structure Placement where
  mapping : LinuxMapping
  backing : Address → Address
  ordinary : Address → Prop
  writable : Address → Prop

def currentView (place : Placement) (s : Machine) : LinuxMapping :=
  {place.mapping with byteAt := fun address => s.mem[(place.backing address).toNat]?.getD 0}

def readBytes (place : Placement) (s : Machine) (base : Address) (size : Nat) : List UInt8 :=
  (List.range size).map fun i => UInt8.ofBitVec
    ((currentView place s).byteAt (base + BitVec.ofNat 64 i))

def readGPR (s : Machine) (register : regidx) : Address :=
  match (rX_bits register).run s with
  | .ok value _ => value
  | .error _ _ => 0

structure Call where
  number : Address
  fd : Address
  payload : Address
  payloadLength : Address
  flags : Address
  destination : Address
  destinationLength : Address
  deriving DecidableEq

def arguments (s : Machine) : Call :=
  ⟨readGPR s (r 17), readGPR s (r 10), readGPR s (r 11), readGPR s (r 12),
   readGPR s (r 13), readGPR s (r 14), readGPR s (r 15)⟩

def dataAccesses (i : instruction) (s : Machine) :
    Option (Address × Nat) × Option (Address × Nat) :=
  match i with
  | .LOAD (offset, source, _, _, width) =>
      (some (readGPR s source + offset.signExtend 64, width), none)
  | .STORE (offset, _, dest, width) =>
      (none, some (readGPR s dest + offset.signExtend 64, width))
  | _ => (none, none)

inductive Observation where
  | native (pc : Address) (fetches : List (Address × Nat))
      (read write : Option (Address × Nat))
  | sockaddr (observation : Child)
  | send (pc : Address) (fetches : List (Address × Nat)) (call : Call)

def observe (base : Address) (site : Site) (s : Machine) : Observation :=
  let pc := base + BitVec.ofNat 64 site.offset
  let accesses := dataAccesses site.scalar s
  if site.offset = sendOffset then .send pc (granulesAt pc site.encoding) (arguments s)
  else .native pc (granulesAt pc site.encoding) accesses.1 accesses.2

def reply : Completion → Address
  | .accepted count => BitVec.ofNat 64 count
  | .rejected errno => -(errno.toBitVec.zeroExtend 64)

def complete (base : Address) (completion : Completion) (s : Machine) : Machine :=
  put (put (put s .x10 (reply completion)) .nextPC (base + 92#64)) .PC (base + 92#64)


structure Effect where
  call : Call
  payload : List UInt8
  destination : List UInt8
  completion : Completion
  deriving DecidableEq

def transferred (place : Placement) (s : Machine) (result : Completion) : Effect :=
  let call := arguments s
  ⟨call, readBytes place s call.payload call.payloadLength.toNat,
    readBytes place s call.destination call.destinationLength.toNat, result⟩

abbrev ChildReplay := Discv5.ShellSockaddr.RISCV64.Linux.Replay

inductive Replay (place : Placement) (completion : Completion) (base stop : Address) :
    Machine → List Observation → List Effect → Machine → Prop where
  | done (s : Machine) : Replay place completion base stop s [] [] s
  | ordinaryStep {s next result : Machine} {trace : List Observation} {effects : List Effect}
      (site : Site) (listed : site ∈ sites) (ordinary : site.offset ≠ sendOffset)
      (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (active : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retire site.encoding.width site.instr).run s = .ok true next)
      (tail : Replay place completion base stop next trace effects result) :
      Replay place completion base stop s (observe base site s :: trace) effects result
  | enterOS {s trapped outcome : Machine} {trace : List Observation} {effects : List Effect}
      (atPC : s.regs.get? .PC = some (sendPC base))
      (active : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok (.F_Base 0x00000073) s)
      (decoded : (Discv5.LoadBE.RISCV64.Encoding.base 0x00000073).decode.run s = .ok (.ECALL ()) s)
      (trap : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (sendPC base)) trapped)
      (number : (arguments s).number = 206) (flags : (arguments s).flags = 0)
      (tail : Replay place completion base stop (complete base completion trapped) trace effects outcome) :
      Replay place completion base stop s
        (.send (sendPC base) [(sendPC base, 4)] (arguments s) :: trace)
        (transferred place s completion :: effects) outcome
  | inChild {s next result : Machine} {observation : Child} {trace : List Observation}
      {effects : List Effect} (active : pc s ≠ stop)
      (step : ChildReplay (childBase base) (childReturn base) s [observation] next)
      (tail : Replay place completion base stop next trace effects result) :
      Replay place completion base stop s (.sockaddr observation :: trace) effects result

def endpointTag : Discv5.ShellSockaddr.UDPEndpoint → Address
  | .ipv4 .. => 4#64
  | .ipv6 .. => 6#64

def EnvironmentReady (socket : Socket) (action : Action) (completion : Completion) : Prop :=
  ∀ request, route .linux socket action = .issue request → completion.Valid .linux request

def decodedEffects (socket : Socket) (effects : List Effect) : List (Request × Completion) :=
  effects.map fun effect => (⟨UInt64.ofBitVec effect.call.fd, socket.identity,
    effect.destination, effect.payload⟩, effect.completion)

def publicLayoutLength (family : UInt64) (tag : Address) : Nat :=
  if family == 4 && tag == 4#64 then 16
  else if family == 6 then 28
  else 0

def publicShape : Action → Option (Address × Nat)
  | .other _ => none
  | .send endpoint payload => some (endpointTag endpoint, payload.length)

def publicEvent (family : UInt64) (shape : Option (Address × Nat)) (error : UInt64) : SentEvent :=
  match shape with
  | none => { error := invalidArgument .linux }
  | some (tag, _) =>
    if publicLayoutLength family tag = 0 then { error := unsupportedFamily .linux }
    else { error := error }

def Finished (place : Placement) (completion : Completion) (s t : Machine)
    (trace : List Observation) (effects : List Effect) : Prop :=
  Replay place completion (pc s) (link s) s trace effects t ∧ t.regs.get? .PC = some (link s)

end Discv5.ShellSend.RISCV64.Linux
