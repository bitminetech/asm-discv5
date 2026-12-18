import Requirements.Discv5ShellOpenOwnership

namespace Discv5.ShellOpen.Linux

open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Linux (Word Socket)
open Discv5.ShellClose.Windows (Completion ResourceState)
open Discv5.ShellEndpoint (Sockaddr)
open Discv5.Baseline (Address)

structure Numbers where
  socket : Word
  setOption : Word
  bind : Word
  name : Word
  close : Word

def generic : Numbers := ⟨198, 208, 200, 204, 57⟩
def amd64 : Numbers := ⟨41, 54, 49, 51, 3⟩

structure Scratch where
  address : Address
  length : Address
  option : Address

/-- Observations include precisely the argument registers consumed by the
selected syscall. In particular the fourth argument on x86-64 comes from
r10, and close consumes only the descriptor. -/
inductive Call where
  | socket (number domain kind protocol : Word)
  | setOption (number fd level option ptr length : Word) (value : BitVec 32)
  | bind (number fd ptr length : Word) (bytes : List UInt8)
  | name (number fd ptr lengthPtr : Word) (capacity : BitVec 32)
  | close (number fd : Word)
  deriving DecidableEq

inductive Operation where
  | socket | setOption | bind | name | close
  deriving DecidableEq

def request (nums : Numbers) (p : Scratch) (e : UDPEndpoint) (h : Socket) : Operation → Call
  | .socket => .socket nums.socket (domain .linux e) 2 0
  | .setOption => .setOption nums.setOption h.fd 41 26 p.option 4 0
  | .bind => .bind nums.bind h.fd p.address (BitVec.ofNat 64 (bindBytes .linux e).length)
      (bindBytes .linux e)
  | .name => .name nums.name h.fd p.address p.length 128
  | .close => .close nums.close h.fd

/-- Every supplied update targets a byte within the 128-byte address or
four-byte socklen loan. A failing getsockname may modify either buffer.
An untouched byte retains its value. -/
structure Writes where
  address : List (Fin 128 × UInt8)
  length : List (Fin 4 × UInt8)

def Writes.none : Writes := ⟨[], []⟩

def Writes.patch (p : Scratch) (w : Writes) : List (Address × UInt8) :=
  w.address.map (fun item => (p.address + BitVec.ofNat 64 item.1.val, item.2)) ++
    w.length.map (fun item => (p.length + BitVec.ofNat 64 item.1.val, item.2))

structure Exchange where
  replies : Replies
  writes : Writes

def result {α : Type} (value : α → Word) : Reply α → Word
  | .ok a => value a
  | .error code => -errorWord code

def closeResult : Completion → Word
  | .ok => 0
  | .error code _ => -code.zeroExtend 64

def returned (q : Replies) : Operation → Word
  | .socket => result Socket.fd q.socket
  | .setOption => result (fun _ => 0) q.dual
  | .bind => result (fun _ => 0) q.bind
  | .name => result (fun _ => 0) q.name
  | .close => closeResult q.close

def changes (c : Exchange) : Operation → Writes
  | .name => c.writes
  | _ => .none

structure Receipt where
  call : Call
  result : Word
  writes : Writes

def receipt (nums : Numbers) (p : Scratch) (e : UDPEndpoint) (h : Socket)
    (c : Exchange) (op : Operation) : Receipt :=
  ⟨request nums p e h op, returned c.replies op, changes c op⟩

def effect (e : UDPEndpoint) (h : Socket) (q : Replies) : Operation → Effect
  | .socket => .socket (domain .linux e) 2 0 q.socket
  | .setOption => .setOption h 41 26 0 4 q.dual
  | .bind => .bind h (bindBytes .linux e) q.bind
  | .name => .name h 128 q.name
  | .close => .close h q.close

/-- Actual native effects are related to protocol actions by exact request,
reply and write-set equality. No pointer or arbitrary register contents
are projected into the ownership record. -/
def Corresponds (nums : Numbers) (p : Scratch) (e : UDPEndpoint) (c : Exchange)
    (receipts : List Receipt) (actions : List Effect) : Prop :=
  ∃ h ops, (c.replies.socket = .ok h ∨ ops = [.socket]) ∧
    receipts = ops.map (receipt nums p e h c) ∧ actions = ops.map (effect e h c.replies)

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
  .socket :: (match q.socket with
    | .error _ => []
    | .ok _ => afterAcquire e q)

def allocated (q : Replies) : Socket :=
  match q.socket with
  | .ok h => h
  | .error _ => ⟨-1, 0⟩

def nativeTrace (nums : Numbers) (p : Scratch) (e : UDPEndpoint) (c : Exchange) : List Receipt :=
  (schedule e c.replies).map (receipt nums p e (allocated c.replies) c)

def ValidClose : Completion → Prop
  | .ok => True
  | .error code freed => freed = true ∧ 0 < code.toNat ∧ code.toNat ≤ 4095

structure Available (e : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Exchange) : Prop where
  ready : Ready .linux e owner r c.replies
  close : ValidClose c.replies.close

end Discv5.ShellOpen.Linux
