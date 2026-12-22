import Models.Discv5ShellReceiveX86_64WindowsImage
import Models.Discv5ShellReceiveWindowsBoundary
import Models.Discv5ShellReceiveX86_64LinuxReplay
import Requirements.Discv5ShellNowX86_64Windows
import Requirements.Discv5ShellEndpointX86_64

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.X86_64.Windows (Completion Grants)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellEndpoint.X86_64 (Completed)

def resume (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def localBase (s : Cpu) : Val := s.regs.rsp - 248
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 304, 304⟩
def returnWord (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def context (s : Cpu) : Region := ⟨s.regs.rdi, 64⟩
def deadlineWord (s : Cpu) : Region := ⟨s.regs.rsi, 8⟩
def event (s : Cpu) : Region := ⟨s.regs.rdx, eventCapacity⟩

def iatRegions (base : Val) : List Region :=
  [⟨pollPC base + 6 + 0x136a, 8⟩, ⟨receivePC base + 6 + 0x138a, 8⟩,
   ⟨errorPC base + 6 + 0x13a2, 8⟩]

def ownerReads (s : Cpu) : List Region :=
  [stack s, returnWord s, context s, deadlineWord s] ++ iatRegions s.rip

def ownerWrites (s : Cpu) : List Region := [stack s, event s]

def InLoan (regions : List Region) (pointer : Val) (size : Nat) : Prop :=
  ∀ offset < size, ∃ region ∈ regions, region.Contains (pointer + BitVec.ofNat 64 offset)

def Reads (grants : Grants) (owner : Cpu) (address : Val) (size : Nat) : Prop :=
  InLoan (ownerReads owner) address size ∧
    ∀ k < size, let p := address + BitVec.ofNat 64 k
      grants.readable p ∧ canonical p = true

def Writes (grants : Grants) (owner : Cpu) (address : Val) (size : Nat) : Prop :=
  InLoan (ownerWrites owner) address size ∧
    ∀ k < size, let p := address + BitVec.ofNat 64 k
      grants.writable p ∧ canonical p = true

def observe (s : Cpu) (instr : Instr) : Access :=
  match instr.op with
  | .jmp (.indirect (.mem ea)) =>
    ⟨s.rip, instr.len, some (ea.addr s (s.rip + BitVec.ofNat 64 instr.len), 8), none⟩
  | _ => Discv5.ShellReceive.X86_64.Linux.observe s instr

def AccessLoan (grants : Grants) (owner s : Cpu) (instr : Instr) : Prop :=
  let observed := observe s instr
  (∀ p n, observed.read = some (p, n) → Reads grants owner p n) ∧
    (∀ p n, observed.write = some (p, n) → Writes grants owner p n)

def pollCall (s : Cpu) : PollCall :=
  let ptr := s.regs.rcx
  ⟨ptr, s.regs.rdx.truncate 32, s.regs.r8.truncate 32,
    s.mem.readSize .q ptr, (s.mem.readSize .w (ptr + 8)).truncate 16⟩

def receiveCall (s : Cpu) : ReceiveCall :=
  let sender := s.mem.readSize .q (s.regs.rsp + 40)
  let length := s.mem.readSize .q (s.regs.rsp + 48)
  ⟨s.regs.rcx, s.regs.rdx, s.regs.r8.truncate 32, s.regs.r9.truncate 32,
    sender, length, (s.mem.readSize .d length).truncate 32⟩

def homeLoan (g : Grants) (owner s : Cpu) : Prop :=
  Reads g owner s.regs.rsp 8 ∧ Writes g owner (s.regs.rsp + 8) 32

def pollLoan (g : Grants) (owner s : Cpu) : Prop :=
  homeLoan g owner s ∧ Reads g owner (pollCall s).record 10 ∧
    Writes g owner ((pollCall s).record + 10) 2

def receiveLoan (g : Grants) (owner s : Cpu) : Prop :=
  let call := receiveCall s
  homeLoan g owner s ∧ Reads g owner (s.regs.rsp + 40) 16 ∧
  Writes g owner call.payload packetCapacity ∧ Writes g owner call.sender senderCapacity ∧
  Reads g owner call.senderLength 4 ∧ Writes g owner call.senderLength 4

def pollMemory (c : PollCompletion) (s : Cpu) : Mem :=
  c.revents.elim s.mem (fun bits => s.mem.writeSize .w ((pollCall s).record + 10) (bits.zeroExtend 64))

def writeBytes (m : Mem) (base : Val) (patches : List (Nat × UInt8)) : Mem :=
  patches.foldl (fun a (i, b) => a.write (base + BitVec.ofNat 64 i) b.toBitVec) m

def receiveMemory {socket : Socket} (c : ReceiveCompletion socket) (s : Cpu) : Mem :=
  let arg := receiveCall s
  let data := writeBytes s.mem arg.payload c.payloadPatches
  let sender := writeBytes data arg.sender (c.senderPatches.map fun (i,b) => (i.val, b))
  c.senderLength.elim sender (fun len => sender.writeSize .d arg.senderLength (len.zeroExtend 64))

def receiveSenderValid {socket : Socket} (s : Cpu) (completion : ReceiveCompletion socket) : Prop :=
  match completion.reply with
  | .transferred datagram =>
    let returned := {s with mem := receiveMemory completion s, regs := { s.regs with rdi := (receiveCall s).sender }}
    let sender := Discv5.ShellEndpoint.X86_64.fields .windows returned
    Discv5.ShellEndpoint.reference sender = Discv5.ShellEndpoint.reference datagram.sender
  | _ => True

structure APIs where
  clock : Val
  poll : Val
  receive : Val
  error : Val

inductive Site
  | wrapper (index : Fin chunks.length)
  | pollThunk
  | receiveThunk
  | errorThunk

def Site.pc (base : Val) : Site → Val
  | .wrapper index => base + BitVec.ofNat 64 offsets[index.val]!
  | .pollThunk => pollPC base
  | .receiveThunk => receivePC base
  | .errorThunk => errorPC base

def Site.encoding : Site → List UInt8
  | .wrapper index => chunks[index.val]!
  | .pollThunk => Windows.pollThunk
  | .receiveThunk => Windows.receiveThunk
  | .errorThunk => Windows.errorThunk

def codeRegions (base : Val) : List Region :=
  [⟨base, body.length⟩, ⟨pollPC base, 6⟩, ⟨receivePC base, 6⟩, ⟨errorPC base, 6⟩]

def fetch := Discv5.ShellNow.X86_64.Windows.fetch

def nativeReturn (registers : Completion) (status : BitVec 32) (m : Mem) (s : Cpu) : Cpu :=
  let after := registers.finish s
  let value := registers.rax.extractLsb' 32 32 ++ status
  {after with regs := {after.regs with rax := value}, mem := registers.writeHome s.regs.rsp m}

inductive Effect (socket : Socket)
  | clock (completion : Completion)
  | poll (args : PollCall) (completion : PollCompletion) (registers : Completion)
  | receive (args : ReceiveCall) (completion : ReceiveCompletion socket) (registers : Completion)
  | lastError (value : UInt32) (registers : Completion)

inductive Trace
  | nativeInstruction (observation : Access)
  | clock (observation : Discv5.ShellNow.X86_64.Windows.Observation)
  | endpoint (observation : Access)
  | poll (pc : Val) (args : PollCall) (homeOffsets : List Nat)
  | receive (pc : Val) (args : ReceiveCall) (payloadOffsets senderOffsets homeOffsets : List Nat)
  | lastError (pc : Val) (homeOffsets : List Nat)

def homeOffsets (c : Completion) : List Nat :=
  c.homeWrites.map fun (i, _) => i.val

inductive Replay (g : Grants) (api : APIs) (owner : Cpu) (socket : Socket) :
    Cpu → Option UInt32 → List Trace → List (Effect socket) → Cpu → Option UInt32 → Prop
  | done (s : Cpu) (error : Option UInt32) : Replay g api owner socket s error [] [] s error
  | instruction {s t : Cpu} {old final : Option UInt32} {trace effects}
      (site : Site) (instr : Instr)
      (running : s.ms = none) (inside : s.rip ≠ resume owner) (pc : s.rip = site.pc owner.rip)
      (bytes : fetch s site.encoding.length = site.encoding)
      (decoded : decode site.encoding = some instr)
      (loan : AccessLoan g owner s instr)
      (tail : Replay g api owner socket (step instr s) old trace effects t final) :
      Replay g api owner socket s old (.nativeInstruction (observe s instr) :: trace) effects t final
  | clock {s next t : Cpu} {old final : Option UInt32} {trace childTrace effects} (completion : Completion)
      (atClock : s.rip = clockPC owner.rip)
      (link : resume s = owner.rip + 0x1f ∨ resume s = owner.rip + 0x109)
      (frame : s.regs.rsp = localBase owner - 8)
      (entry : Discv5.ShellNow.X86_64.Windows.Entry g api.clock s)
      (run : Discv5.ShellNow.X86_64.Windows.Finished api.clock completion s next childTrace)
      (tail : Replay g api owner socket next old trace effects t final) :
      Replay g api owner socket s old (childTrace.map .clock ++ trace) (.clock completion :: effects) t final
  | endpoint {s next t : Cpu} {old final : Option UInt32} {trace childTrace effects}
      (atEndpoint : s.rip = endpointPC owner.rip) (link : resume s = owner.rip + 0xc8)
      (frame : s.regs.rsp = localBase owner - 8)
      (entry : Discv5.ShellEndpoint.X86_64.Entry .windows ⟨g.executable, g.readable, g.writable⟩ s)
      (source : Reads g owner s.regs.rdi 24) (target : Writes g owner s.regs.rsi 32)
      (run : Completed .windows s.rip (resume s) s childTrace next)
      (tail : Replay g api owner socket next old trace effects t final) :
      Replay g api owner socket s old (childTrace.map .endpoint ++ trace) effects t final
  | poll {s t : Cpu} {trace effects} {final : Option UInt32} {ms : Nat}
      (registers : Completion) (completion : PollCompletion)
      (running : s.ms = none) (atAPI : s.rip = api.poll) (link : resume s = owner.rip + 0x65)
      (frame : s.regs.rsp = localBase owner - 8)
      (args : (pollCall s).arguments socket ms) (loan : pollLoan g owner s)
      (tail : Replay g api owner socket (nativeReturn registers completion.status (pollMemory completion s) s)
        completion.lastError trace effects t final) :
      Replay g api owner socket s none (.poll s.rip (pollCall s) (homeOffsets registers) :: trace)
        (.poll (pollCall s) completion registers :: effects) t final
  | receive {s t : Cpu} {trace effects} {final : Option UInt32}
      (registers : Completion) (completion : ReceiveCompletion socket)
      (running : s.ms = none) (atAPI : s.rip = api.receive) (link : resume s = owner.rip + 0xb1)
      (frame : s.regs.rsp = localBase owner - 8)
      (args : (receiveCall s).arguments socket) (loan : receiveLoan g owner s)
      (sender : receiveSenderValid s completion)
      (tail : Replay g api owner socket (nativeReturn registers completion.status (receiveMemory completion s) s)
        completion.lastError trace effects t final) :
      Replay g api owner socket s none
        (.receive s.rip (receiveCall s) completion.publicPayloadOffsets
          (completion.senderPatches.map fun (i, _) => i.val) (homeOffsets registers) :: trace)
        (.receive (receiveCall s) completion registers :: effects) t final
  | lastError {s t : Cpu} {trace effects} {final : Option UInt32} (registers : Completion)
      (error : UInt32) (valid : validError .windows error)
      (running : s.ms = none) (atAPI : s.rip = api.error) (link : resume s = owner.rip + 0x11c)
      (frame : s.regs.rsp = localBase owner - 8) (loan : homeLoan g owner s)
      (tail : Replay g api owner socket (nativeReturn registers error.toBitVec s.mem s)
        none trace effects t final) :
      Replay g api owner socket s (some error) (.lastError s.rip (homeOffsets registers) :: trace)
        (.lastError error registers :: effects) t final

theorem Replay.append {s t u old middle final trace later effects rest}
    (first : Replay g api owner socket s old trace effects t middle)
    (second : Replay g api owner socket t middle later rest u final) :
    Replay g api owner socket s old (trace ++ later) (effects ++ rest) u final := by
  induction first with
  | done => exact second
  | instruction site instr running inside pc bytes decoded loan tail ih =>
      exact .instruction site instr running inside pc bytes decoded loan (ih second)
  | clock completion atClock link frame entry run tail ih =>
      simpa only [List.append_assoc, List.cons_append] using
        Replay.clock completion atClock link frame entry run (ih second)
  | endpoint atEndpoint link frame entry source target run tail ih =>
      simpa only [List.append_assoc] using
        Replay.endpoint atEndpoint link frame entry source target run (ih second)
  | poll registers completion running atAPI link frame args loan tail ih =>
      exact .poll registers completion running atAPI link frame args loan (ih second)
  | receive registers completion running atAPI link frame args loan sender tail ih =>
      exact .receive registers completion running atAPI link frame args loan sender (ih second)
  | lastError registers error valid running atAPI link frame loan tail ih =>
      exact .lastError registers error valid running atAPI link frame loan (ih second)

end Discv5.ShellReceive.X86_64.Windows
