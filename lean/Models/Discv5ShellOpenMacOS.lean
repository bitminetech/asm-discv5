import Models.Discv5ShellOpenLinux

namespace Discv5.ShellOpen.MacOS

open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket closed)
open Discv5.ShellClose.Windows (Completion ResourceState)
open Discv5.ShellEndpoint (Sockaddr)
open Discv5.Baseline (Address)

abbrev Scratch := Linux.Scratch

inductive Operation where
  | errnoAddress | socket | setOption | bind | name | close
  deriving DecidableEq

/-- Darwin file descriptors and socklen_t values use the low 32 bits of
their argument registers. The address loan covers the initialized prefix. -/
inductive Call where
  | errnoAddress
  | socket (domain kind protocol : BitVec 32)
  | setOption (fd level option : BitVec 32) (ptr : Address) (size value : BitVec 32)
  | bind (fd : BitVec 32) (ptr : Address) (size : BitVec 32) (bytes : List UInt8)
  | name (fd : BitVec 32) (ptr len : Address) (capacity : BitVec 32)
  | close (fd : BitVec 32)
  deriving DecidableEq

def request (p : Scratch) (e : UDPEndpoint) (h : Socket) : Operation → Call
  | .errnoAddress => .errnoAddress
  | .socket => .socket ((domain .macos e).truncate 32) 2 0
  | .setOption => .setOption (h.fd.truncate 32) 41 27 p.option 4 0
  | .bind => .bind (h.fd.truncate 32) p.address (BitVec.ofNat 32 (bindBytes .macos e).length) (bindBytes .macos e)
  | .name => .name (h.fd.truncate 32) p.address p.length 128
  | .close => .close (h.fd.truncate 32)

/-- The thread's errno address remains live throughout setup. The value
after a successful native call is unspecified. A failure supplies its
own error, including a late error from a dispatched close. -/
structure Exchange where
  replies : Replies
  tls : Address
  incidental : Operation → BitVec 32
  name : Linux.Writes

def errorOf {α : Type} : Reply α → Option UInt32
  | .error err => some err
  | .ok _ => none

def failureCode (q : Replies) : Operation → Option UInt32
  | .errnoAddress => none
  | .socket => errorOf q.socket
  | .setOption => errorOf q.dual
  | .bind => errorOf q.bind
  | .name => errorOf q.name
  | .close => match q.close with
    | .ok => none
    | .error code _ => some (UInt32.ofBitVec code)

def errno (c : Exchange) (op : Operation) : BitVec 32 :=
  match failureCode c.replies op with
  | some err => err.toBitVec
  | none => c.incidental op

def status {α : Type} : Reply α → Word
  | .error _ => 0xffffffff
  | .ok _ => 0

def returned (c : Exchange) : Operation → Word
  | .errnoAddress => c.tls
  | .socket => match c.replies.socket with
    | .ok h => h.fd
    | .error _ => 0xffffffff
  | .setOption => status c.replies.dual
  | .bind => status c.replies.bind
  | .name => status c.replies.name
  | .close => c.replies.close.result.zeroExtend 64

def writes (c : Exchange) : Call → List (Address × UInt8)
  | .name _ addr len _ => c.name.patch ⟨addr, len, 0⟩
  | _ => []

structure Receipt where
  call : Call
  result : Word
  tls : Address
  value : BitVec 32
  edits : List (Address × UInt8)

def observed (c : Exchange) (op : Operation) (call : Call) : Receipt :=
  ⟨call, returned c op, c.tls, errno c op, writes c call⟩

def receipt (p : Scratch) (e : UDPEndpoint) (h : Socket) (c : Exchange) (op : Operation) : Receipt :=
  observed c op (request p e h op)

def effect (e : UDPEndpoint) (h : Socket) (q : Replies) : Operation → Effect
  | .errnoAddress => .errnoAddress
  | .socket => .socket (domain .macos e) 2 0 q.socket
  | .setOption => .setOption h 41 27 0 4 q.dual
  | .bind => .bind h (bindBytes .macos e) q.bind
  | .name => .name h 128 q.name
  | .close => .close h q.close

def Corresponds (p : Scratch) (e : UDPEndpoint) (c : Exchange)
    (receipts : List Receipt) (actions : List Effect) : Prop :=
  ∃ h ops, (c.replies.socket = .ok h ∨ ops = [.errnoAddress, .socket]) ∧
    receipts = ops.map (receipt p e h c) ∧ actions = ops.map (effect e h c.replies)

def afterBind (q : Replies) : List Operation :=
  match q.bind with
  | .error _ => [.close]
  | .ok () => match q.name with
    | .error _ => [.name, .close]
    | .ok _ => [.name]

def afterAcquire (e : UDPEndpoint) (q : Replies) : List Operation :=
  if family e = 6 then
    .setOption :: (match q.dual with
      | .error _ => [.close]
      | .ok () => .bind :: afterBind q)
  else .bind :: afterBind q

def schedule (e : UDPEndpoint) (q : Replies) : List Operation :=
  .errnoAddress :: .socket :: (match q.socket with
    | .error _ => []
    | .ok _ => afterAcquire e q)

def nativeTrace (p : Scratch) (e : UDPEndpoint) (c : Exchange) : List Receipt :=
  (schedule e c.replies).map (receipt p e (Linux.allocated c.replies) c)

end Discv5.ShellOpen.MacOS
