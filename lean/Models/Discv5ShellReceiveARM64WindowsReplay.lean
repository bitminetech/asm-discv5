import Models.Discv5ShellReceiveARM64WindowsImage
import Models.Discv5ShellReceiveWindowsBoundary
import Requirements.Discv5ShellNowARM64System
import Requirements.Discv5ShellEndpointARM64

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.ARM64.System (Completion)
open Discv5.ShellSockaddr.ARM64 (Observation observe)
open Discv5.ShellEndpoint.ARM64 (Completed)

abbrev Slot := Fin words.length
private abbrev r : BitVec 5 → Reg := .gpr

def pcAt (base : Address) (slot : Slot) : Address := base + BitVec.ofNat 64 (4 * slot.val)
def resume (s : State) : Address := s.readReg64 .lr
def localBase (s : State) : Address := s.sp - 224
def stack (s : State) : Region := ⟨s.sp - 304, 304⟩
def context (s : State) : Region := ⟨s.readReg64 .x0, 64⟩
def deadlineWord (s : State) : Region := ⟨s.readReg64 .x1, 8⟩
def event (s : State) : Region := ⟨s.readReg64 .x2, eventCapacity⟩

def iatSlot (thunk : Address) (offset : Address) : Address :=
  (thunk &&& 0xfffffffffffff000) + 0x1000 + offset

def iatRegions (base : Address) : List Region :=
  [⟨iatSlot (pollPC base) 0xb80, 8⟩, ⟨iatSlot (receivePC base) 0xbb0, 8⟩,
   ⟨iatSlot (errorPC base) 0xb78, 8⟩]

def ownerReads (s : State) : List Region := [stack s, context s, deadlineWord s] ++ iatRegions s.pc
def ownerWrites (s : State) : List Region := [stack s, event s]

def InLoan (regions : List Region) (pointer : Address) (size : Nat) : Prop :=
  ∀ offset < size, ∃ region ∈ regions, region.Contains (pointer + BitVec.ofNat 64 offset)

def Reads (owner s : State) (address : Address) (size : Nat) : Prop :=
  InLoan (ownerReads owner) address size ∧ s.mem.canRead address size = true

def Writes (owner s : State) (address : Address) (size : Nat) : Prop :=
  InLoan (ownerWrites owner) address size ∧ s.mem.canWrite address size = true

def AccessLoan (owner s : State) (instr : Instr) : Prop :=
  let observed := observe instr s
  (∀ p n, observed.read = some (p, n) → Reads owner s p n) ∧
    (∀ p n, observed.write = some (p, n) → Writes owner s p n)

def pollCall (s : State) : PollCall :=
  let ptr := s.readReg64 .x0
  ⟨ptr, (s.readReg64 .x1).truncate 32, (s.readReg64 .x2).truncate 32,
    s.mem.read64 ptr, s.mem.read16 (ptr + 8)⟩

def receiveCall (s : State) : ReceiveCall :=
  let length := s.readReg64 (r 5)
  ⟨s.readReg64 .x0, s.readReg64 .x1, (s.readReg64 .x2).truncate 32,
    (s.readReg64 (r 3)).truncate 32, s.readReg64 (r 4), length, s.mem.read32 length⟩

def pollLoan (owner s : State) : Prop :=
  Reads owner s (pollCall s).record 10 ∧ Writes owner s ((pollCall s).record + 10) 2

def receiveLoan (owner s : State) : Prop :=
  let call := receiveCall s
  Writes owner s call.payload packetCapacity ∧ Writes owner s call.sender senderCapacity ∧
  Reads owner s call.senderLength 4 ∧ Writes owner s call.senderLength 4

def pollMemory (c : PollCompletion) (s : State) : Memory :=
  c.revents.elim s.mem (fun bits => s.mem.write16 ((pollCall s).record + 10) bits)

def writeBytes (m : Memory) (base : Address) (patches : List (Nat × UInt8)) : Memory :=
  patches.foldl (fun a (i, b) => a.write8 (base + BitVec.ofNat 64 i) b.toBitVec) m

def receiveMemory {socket : Socket} (c : ReceiveCompletion socket) (s : State) : Memory :=
  let arg := receiveCall s
  let data := writeBytes s.mem arg.payload c.payloadPatches
  let sender := writeBytes data arg.sender (c.senderPatches.map fun (i,b) => (i.val, b))
  c.senderLength.elim sender (sender.write32 arg.senderLength)

def receiveSenderValid {socket : Socket} (before : State) (completion : ReceiveCompletion socket) : Prop :=
  match completion.reply with
  | .transferred datagram =>
    let returned := (before.setMem (receiveMemory completion before)).writeReg64 .x0 (receiveCall before).sender
    let sender := Discv5.ShellEndpoint.ARM64.fields .windows returned
    Discv5.ShellEndpoint.reference sender = Discv5.ShellEndpoint.reference datagram.sender
  | _ => True

structure APIs where
  clock : Address
  poll : Address
  receive : Address
  error : Address

def atSlot (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 (offset * 4)

/-- Every fetched word in the wrapper or one of its three Winsock thunks
is selected at its mapped address. The clock and endpoint execute under their
registered checked segments at their native call targets. -/
def program (base : Address) : Program :=
  Program.ofWords base words [] id

def codeRegions (base : Address) : List Region :=
  [⟨base, body.length⟩, ⟨pollPC base, 12⟩, ⟨receivePC base, 12⟩, ⟨errorPC base, 12⟩]

def InCode (base pc : Address) : Prop := ∃ region ∈ codeRegions base, region.Contains pc

/-- The fetched instruction is attributed to its exact word in the loaded
wrapper or a named Winsock thunk. -/
def ImageInstruction (base pc : Address) (instr : Instr) : Prop :=
  ∃ (start : Address) (text : List (BitVec 32)),
    (start, text) ∈ [(base, words), (pollPC base, pollThunk),
      (receivePC base, receiveThunk), (errorPC base, errorThunk)] ∧
    ∃ slot : Fin text.length, pc = start + BitVec.ofNat 64 (4 * slot.val) ∧
      decode text[slot.val] = some instr

def nativeReturn (registers : Completion) (status : BitVec 32) (m : Memory) (s : State) : State :=
  let value := (registers.scratch 0).extractLsb' 32 32 ++ status
  ((registers.state s).writeReg64 .x0 value).setMem m

inductive Effect (socket : Socket)
  | clock (completion : Completion)
  | poll (args : PollCall) (completion : PollCompletion) (registers : Completion)
  | receive (args : ReceiveCall) (completion : ReceiveCompletion socket) (registers : Completion)
  | lastError (value : UInt32) (registers : Completion)

inductive Trace
  | nativeInstruction (observation : Observation)
  | clock (observation : Discv5.ShellNow.ARM64.System.Observation)
  | endpoint (observation : Observation)
  | poll (pc : Address) (args : PollCall)
  | receive (pc : Address) (args : ReceiveCall) (payloadOffsets : List Nat) (senderOffsets : List Nat)
  | lastError (pc : Address)

/-- The optional error records the thread-local diagnostic established by
the preceding failure. It is consumed on the immediate WSAGetLastError call.
A successful native call creates no pending work or post-return loan. -/
inductive Replay (api : APIs) (owner : State) (socket : Socket) :
    State → Option UInt32 → List Trace → List (Effect socket) → State → Option UInt32 → Prop
  | done (s : State) (error : Option UInt32) : Replay api owner socket s error [] [] s error
  | instruction {s t : State} {old final : Option UInt32} {trace effects} (instr : Instr)
      (running : s.status = .Running) (inside : s.pc ≠ resume owner) (site : InCode owner.pc s.pc)
      (fetched : (program owner.pc).fetchMem s.mem s.pc = some instr)
      (encoded : ImageInstruction owner.pc s.pc instr)
      (loan : AccessLoan owner s instr)
      (tail : Replay api owner socket ((program owner.pc).evalInst instr s) old trace effects t final) :
      Replay api owner socket s old (.nativeInstruction (observe instr s) :: trace) effects t final
  | clock {s next t : State} {old final : Option UInt32} {trace childTrace effects} (completion : Completion)
      (atClock : s.pc = clockPC owner.pc)
      (link : resume s = atSlot owner.pc 10 ∨ resume s = atSlot owner.pc 60)
      (frame : s.sp = localBase owner)
      (entry : Discv5.ShellNow.ARM64.System.Entry .windows api.clock s)
      (run : Discv5.ShellNow.ARM64.System.Returned .windows s.pc api.clock (resume s)
        completion s childTrace next)
      (tail : Replay api owner socket next old trace effects t final) :
      Replay api owner socket s old (childTrace.map .clock ++ trace) (.clock completion :: effects) t final
  | endpoint {s next t : State} {old final : Option UInt32} {trace childTrace effects}
      (atEndpoint : s.pc = endpointPC owner.pc) (link : resume s = atSlot owner.pc 43)
      (entry : Discv5.ShellEndpoint.ARM64.Entry .windows s)
      (source : Reads owner s (s.readReg64 .x0) 24)
      (target : Writes owner s (s.readReg64 .x1) 32)
      (run : Completed .windows s.pc (resume s) s childTrace next)
      (tail : Replay api owner socket next old trace effects t final) :
      Replay api owner socket s old (childTrace.map .endpoint ++ trace) effects t final
  | poll {s t : State} {trace effects} {final : Option UInt32} {ms : Nat}
      (registers : Completion) (completion : PollCompletion)
      (running : s.status = .Running) (atAPI : s.pc = api.poll) (link : resume s = atSlot owner.pc 24)
      (stackPointer : s.sp = localBase owner)
      (args : (pollCall s).arguments socket ms) (loan : pollLoan owner s)
      (tail : Replay api owner socket (nativeReturn registers completion.status (pollMemory completion s) s)
        completion.lastError trace effects t final) :
      Replay api owner socket s none (.poll s.pc (pollCall s) :: trace)
        (.poll (pollCall s) completion registers :: effects) t final
  | receive {s t : State} {trace effects} {final : Option UInt32}
      (registers : Completion) (completion : ReceiveCompletion socket)
      (running : s.status = .Running) (atAPI : s.pc = api.receive) (link : resume s = atSlot owner.pc 37)
      (stackPointer : s.sp = localBase owner)
      (args : (receiveCall s).arguments socket) (loan : receiveLoan owner s)
      (sender : receiveSenderValid s completion)
      (tail : Replay api owner socket (nativeReturn registers completion.status (receiveMemory completion s) s)
        completion.lastError trace effects t final) :
      Replay api owner socket s none
        (.receive s.pc (receiveCall s) completion.publicPayloadOffsets
          (completion.senderPatches.map fun (i, _) => i.val) :: trace)
        (.receive (receiveCall s) completion registers :: effects) t final
  | lastError {s t : State} {trace effects} {final : Option UInt32} (registers : Completion)
      (error : UInt32) (valid : validError .windows error)
      (running : s.status = .Running) (atAPI : s.pc = api.error) (link : resume s = atSlot owner.pc 66)
      (stackPointer : s.sp = localBase owner)
      (tail : Replay api owner socket (nativeReturn registers error.toBitVec s.mem s)
        none trace effects t final) :
      Replay api owner socket s (some error) (.lastError s.pc :: trace) (.lastError error registers :: effects) t final

theorem Replay.append {s t u old middle final trace later effects rest}
    (first : Replay api owner socket s old trace effects t middle)
    (second : Replay api owner socket t middle later rest u final) :
    Replay api owner socket s old (trace ++ later) (effects ++ rest) u final := by
  induction first with
  | done => exact second
  | instruction instr running inside site fetched encoded loan tail ih =>
      exact .instruction instr running inside site fetched encoded loan (ih second)
  | clock completion atClock link frame entry run tail ih =>
      simpa only [List.append_assoc, List.cons_append] using
        Replay.clock completion atClock link frame entry run (ih second)
  | endpoint atEndpoint link entry source target run tail ih =>
      simpa only [List.append_assoc] using
        Replay.endpoint atEndpoint link entry source target run (ih second)
  | poll registers completion running atAPI link stackPointer args loan tail ih =>
      exact .poll registers completion running atAPI link stackPointer args loan (ih second)
  | receive registers completion running atAPI link stackPointer args loan sender tail ih =>
      exact .receive registers completion running atAPI link stackPointer args loan sender (ih second)
  | lastError registers error valid running atAPI link stackPointer tail ih =>
      exact .lastError registers error valid running atAPI link stackPointer (ih second)

end Discv5.ShellReceive.ARM64.Windows
