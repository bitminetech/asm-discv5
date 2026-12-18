import Models.Discv5ShellOpenLinux

namespace Discv5.ShellOpen.Windows

open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket closed)
open Discv5.ShellClose.Windows (Completion ResourceState)
open Discv5.ShellEndpoint (Sockaddr)
open Discv5.Baseline (Address)

structure Scratch where
  address : Address
  length : Address
  option : Address
  data : Address

inductive Operation where
  | startup | socket | setOption | ioctl | bind | name | lastError | close | cleanup
  deriving DecidableEq

/-- The native ABI consumes SOCKET and pointer arguments at full width.
The version argument is a WORD. The other scalars are 32-bit values. -/
inductive Call where
  | startup (version : BitVec 16) (data : Address)
  | socket (domain kind protocol : BitVec 32)
  | setOption (fd : Word) (level option : BitVec 32) (ptr : Address) (size value : BitVec 32)
  | ioctl (fd : Word) (cmd : BitVec 32) (ptr : Address) (value : BitVec 32)
  | bind (fd : Word) (ptr : Address) (size : BitVec 32) (bytes : List UInt8)
  | name (fd : Word) (ptr len : Address) (capacity : BitVec 32)
  | lastError | close (fd : Word) | cleanup
  deriving DecidableEq

def request (p : Scratch) (e : UDPEndpoint) (h : Socket) : Operation → Call
  | .startup => .startup 0x202 p.data
  | .socket => .socket ((domain .windows e).truncate 32) 2 0
  | .setOption => .setOption h.fd 41 27 p.option 4 0
  | .ioctl => .ioctl h.fd 0x8004667e p.option 1
  | .bind => .bind h.fd p.address (BitVec.ofNat 32 (bindBytes .windows e).length) (bindBytes .windows e)
  | .name => .name h.fd p.address p.length 128
  | .lastError => .lastError
  | .close => .close h.fd
  | .cleanup => .cleanup

/-- Include partial native writes even when the native operation fails.
The data loan is the 408-byte Win64 WSADATA, excluding alignment padding. -/
structure Exchange where
  replies : Replies
  startup : List (Fin 408 × UInt8)
  ioctl : List (Fin 4 × UInt8)
  name : Linux.Writes

def edits {n : Nat} (base : Address) (items : List (Fin n × UInt8)) : List (Address × UInt8) :=
  items.map fun item => (base + BitVec.ofNat 64 item.1.val, item.2)

def writes (c : Exchange) : Call → List (Address × UInt8)
  | .startup _ p => edits p c.startup
  | .ioctl _ _ p _ => edits p c.ioctl
  | .name _ addr len _ => c.name.patch ⟨addr, len, 0⟩
  | _ => []

def errorOf {α : Type} : Reply α → Option UInt32
  | .error err => some err
  | .ok _ => none

/-- Invalidate the previous error on each intervening call. Only an
immediately preceding failure licenses WSAGetLastError. -/
def pending (q : Replies) : Operation → Option UInt32
  | .socket => errorOf q.socket
  | .setOption => errorOf q.dual
  | .ioctl => errorOf q.nonblocking
  | .bind => errorOf q.bind
  | .name => errorOf q.name
  | _ => none

def status {α : Type} : Reply α → Word
  | .error _ => 0xffffffff
  | .ok _ => 0

/-- The completion provides the upper volatile bits separately for
32-bit integer results. The socket result occupies all 64 bits. -/
def returned (q : Replies) (prior : Option UInt32) : Operation → Word
  | .startup => errorWord ((errorOf q.startup).getD 0)
  | .socket => match q.socket with
    | .ok h => h.fd
    | .error _ => closed
  | .setOption => status q.dual
  | .ioctl => status q.nonblocking
  | .bind => status q.bind
  | .name => status q.name
  | .lastError => errorWord (prior.getD 0)
  | .close => q.close.result.zeroExtend 64
  | .cleanup => q.cleanup.result.zeroExtend 64

structure Receipt where
  call : Call
  result : Word
  changes : List (Address × UInt8)

def observed (c : Exchange) (prior : Option UInt32) (op : Operation) (call : Call) : Receipt :=
  ⟨call, returned c.replies prior op, writes c call⟩

def receipt (p : Scratch) (e : UDPEndpoint) (h : Socket) (c : Exchange)
    (prior : Option UInt32) (op : Operation) : Receipt :=
  observed c prior op (request p e h op)

def record (p : Scratch) (e : UDPEndpoint) (h : Socket) (c : Exchange) :
    Option UInt32 → List Operation → List Receipt
  | _, [] => []
  | prior, op :: rest => receipt p e h c prior op :: record p e h c (pending c.replies op) rest

def Licensed (q : Replies) : Option UInt32 → List Operation → Prop
  | _, [] => True
  | prior, op :: rest =>
    (op = .lastError ↔ prior.isSome = true) ∧ Licensed q (pending q op) rest

def rollbackOps (q : Replies) : List Operation :=
  [.lastError, .close] ++ if q.close.result = 0 then [.cleanup] else []

def bindOps (q : Replies) : List Operation :=
  .bind :: match q.bind with
    | .error _ => rollbackOps q
    | .ok () => .name :: match q.name with
      | .error _ => rollbackOps q
      | .ok _ => []

def modeOps (q : Replies) : List Operation :=
  .ioctl :: match q.nonblocking with
    | .error _ => rollbackOps q
    | .ok () => bindOps q

def familyOps (e : UDPEndpoint) (q : Replies) : List Operation :=
  if family e = 6 then
    .setOption :: match q.dual with
      | .error _ => rollbackOps q
      | .ok () => modeOps q
  else modeOps q

def acquireOps (e : UDPEndpoint) (q : Replies) : List Operation :=
  .socket :: match q.socket with
    | .error _ => [.lastError, .cleanup]
    | .ok _ => familyOps e q

def schedule (e : UDPEndpoint) (q : Replies) : List Operation :=
  .startup :: match q.startup with
    | .error _ => []
    | .ok v => if v = 0x202 then acquireOps e q else [.cleanup]

def nativeTrace (p : Scratch) (e : UDPEndpoint) (c : Exchange) : List Receipt :=
  record p e (Linux.allocated c.replies) c none (schedule e c.replies)

def action (e : UDPEndpoint) (h : Socket) (q : Replies) : Operation → Option Effect
  | .startup => some (.startup 0x202 q.startup)
  | .socket => some (.socket (domain .windows e) 2 0 q.socket)
  | .setOption => some (.setOption h 41 27 0 4 q.dual)
  | .ioctl => some (.ioctl h 0x8004667e 1 q.nonblocking)
  | .bind => some (.bind h (bindBytes .windows e) q.bind)
  | .name => some (.name h 128 q.name)
  | .close => some (.close h q.close)
  | .cleanup => some (.cleanup q.cleanup)
  | .lastError => none

def Corresponds (p : Scratch) (e : UDPEndpoint) (c : Exchange)
    (receipts : List Receipt) (actions : List Effect) : Prop :=
  ∃ h ops, Licensed c.replies none ops ∧
    (∀ op ∈ ops, op ∈ [Operation.setOption, .ioctl, .bind, .name, .close] → c.replies.socket = .ok h) ∧
    receipts = record p e h c none ops ∧ actions = ops.filterMap (action e h c.replies)

end Discv5.ShellOpen.Windows
