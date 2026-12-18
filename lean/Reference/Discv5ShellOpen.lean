import Reference.Discv5ShellReceive
import Reference.Discv5ShellCloseWindows

namespace Discv5.ShellOpen

open Discv5.ShellSockaddr (SockaddrABI UDPEndpoint sockaddr)
open Discv5.ShellEndpoint (Sockaddr)
open Discv5.ShellClose.Linux (Word Socket closed)
open Discv5.ShellClose.Windows (Lifecycle Context Completion ResourceState)
open Discv5.ENREndpoint (Endpoint)

def winsock : SockaddrABI → Bool
  | .windows => true
  | _ => false

def darwin : SockaddrABI → Bool
  | .macos => true
  | _ => false

def family : UDPEndpoint → UInt64
  | .ipv4 .. => 4
  | .ipv6 .. => 6

def domain (abi : SockaddrABI) (e : UDPEndpoint) : Word :=
  match e with
  | .ipv4 .. => 2
  | .ipv6 .. => match abi with
    | .linux => 10
    | .windows => 23
    | .macos => 30

def v6only : SockaddrABI → Word
  | .linux => 26
  | _ => 27

/-- The native adapter normalizes the address family before passing the
returned address to the same EthLib projection as shell_endpoint. -/
def LocalAddress (e : UDPEndpoint) (addr : Sockaddr) : Prop :=
  addr.family = (if family e = 4 then 2 else 10) ∧
    Discv5.ShellEndpoint.udpPort addr ≠ 0

abbrev Reply := Except UInt32

/-- One response per possible request. Only the actually executed prefix
and its cleanup contribute to the trace. The socket identity distinguishes
a later reuse of the same native number. -/
structure Replies where
  startup : Reply (BitVec 16)
  socket : Reply Socket
  dual : Reply Unit
  nonblocking : Reply Unit
  bind : Reply Unit
  name : Reply Sockaddr
  close : Completion
  cleanup : Completion

def ValidReply {α : Type} (abi : SockaddrABI) (success : α → Prop) : Reply α → Prop
  | .ok a => success a
  | .error err => Discv5.ShellReceive.validError abi err

def Fresh (abi : SockaddrABI) (r : ResourceState) (h : Socket) : Prop :=
  h.fd ≠ closed ∧ (winsock abi = false → h.fd.toNat < 2^31) ∧ r.descriptors h.fd = none

/-- An owner is a unique context lease. External calls are synchronous.
A dispatched POSIX close detaches the owned descriptor even on late error.
A Winsock failure can leave either underlying release outcome. -/
structure Ready (abi : SockaddrABI) (e : UDPEndpoint) (owner : Nat) (r : ResourceState)
    (q : Replies) : Prop where
  unused : ¬r.hasReference owner
  startup : winsock abi → ValidReply abi (fun _ => True) q.startup
  socket : ValidReply abi (Fresh abi r) q.socket
  dual : ValidReply abi (fun _ => True) q.dual
  nonblocking : winsock abi → ValidReply abi (fun _ => True) q.nonblocking
  bind : ValidReply abi (fun _ => True) q.bind
  name : ValidReply abi (LocalAddress e) q.name
  detach : winsock abi = false → q.close.released = true

/-- On Darwin the thread-local address is acquired before the first socket
operation. A Windows error receipt includes WSAGetLastError where needed. A transfer contains
only the initialized prefix sent to bind. -/
inductive Effect where
  | errnoAddress
  | startup (version : BitVec 16) (result : Reply (BitVec 16))
  | socket (domain kind protocol : Word) (result : Reply Socket)
  | setOption (socket : Socket) (level option : Word) (value : BitVec 32)
      (size : Nat) (result : Reply Unit)
  | ioctl (socket : Socket) (command value : BitVec 32) (result : Reply Unit)
  | bind (socket : Socket) (bytes : List UInt8) (result : Reply Unit)
  | name (socket : Socket) (capacity : Nat) (result : Reply Sockaddr)
  | close (socket : Socket) (result : Completion)
  | cleanup (result : Completion)

structure Output where
  context : Context
  error : Word
  endpoint : Endpoint
  status : Word := 0
  size : Word := 56
  kind : Word := 6

structure Plan where
  effects : List Effect
  output : Output

def issue (call : Effect) (rest : Plan) : Plan :=
  ⟨call :: rest.effects, rest.output⟩

def failure (err : Word) (life : Lifecycle := .released) (fd : Word := closed) : Plan :=
  ⟨[], ⟨⟨fd, life⟩, err, Endpoint.empty, 0, 56, 6⟩⟩

def errorWord (err : UInt32) : Word := err.toBitVec.zeroExtend 64

def dropStartup (abi : SockaddrABI) (q : Replies) (err : Word) : Plan :=
  if winsock abi then
    issue (.cleanup q.cleanup) (failure err (Discv5.ShellClose.Windows.cleanupOutcome q.cleanup))
  else failure err

def rollback (abi : SockaddrABI) (q : Replies) (h : Socket) (err : UInt32) : Plan :=
  issue (.close h q.close)
    (if winsock abi && q.close.result != 0 then failure (errorWord err) .socketUnknown h.fd
     else dropStartup abi q (errorWord err))

def inspectName (abi : SockaddrABI) (q : Replies) (h : Socket) : Plan :=
  issue (.name h 128 q.name) <|
    match q.name with
    | .error err => rollback abi q h err
    | .ok addr =>
      ⟨[], ⟨⟨h.fd, if winsock abi then .started else .released⟩, 0,
        (Discv5.ShellEndpoint.reference addr).2, 0, 56, 6⟩⟩

def bindBytes (abi : SockaddrABI) (e : UDPEndpoint) : List UInt8 :=
  let bound := sockaddr abi (family e) e
  bound.bytes.take bound.length

def bindSocket (abi : SockaddrABI) (e : UDPEndpoint) (q : Replies) (h : Socket) : Plan :=
  issue (.bind h (bindBytes abi e) q.bind) <|
    match q.bind with
    | .error err => rollback abi q h err
    | .ok () => inspectName abi q h

def setMode (abi : SockaddrABI) (e : UDPEndpoint) (q : Replies) (h : Socket) : Plan :=
  if winsock abi then
    issue (.ioctl h 0x8004667e 1 q.nonblocking) <|
      match q.nonblocking with
      | .error err => rollback abi q h err
      | .ok () => bindSocket abi e q h
  else bindSocket abi e q h

def setFamily (abi : SockaddrABI) (e : UDPEndpoint) (q : Replies) (h : Socket) : Plan :=
  if family e = 6 then
    issue (.setOption h 41 (v6only abi) 0 4 q.dual) <|
      match q.dual with
      | .error err => rollback abi q h err
      | .ok () => setMode abi e q h
  else setMode abi e q h

def acquire (abi : SockaddrABI) (e : UDPEndpoint) (q : Replies) : Plan :=
  issue (.socket (domain abi e) 2 0 q.socket) <|
    match q.socket with
    | .error err => dropStartup abi q (errorWord err)
    | .ok h => setFamily abi e q h

def reference (abi : SockaddrABI) (e : UDPEndpoint) (q : Replies) : Plan :=
  if winsock abi then
    issue (.startup 0x202 q.startup) <|
      match q.startup with
      | .error err => failure (errorWord err)
      | .ok version => if version = 0x202 then acquire abi e q else dropStartup abi q 10092
  else if darwin abi then issue .errnoAddress (acquire abi e q)
  else acquire abi e q

/-- Only Windows also specifies the defensive rejection of a raw family tag.
No native operation has started on this path. -/
def unsupported : Plan := failure 10047

end Discv5.ShellOpen
