import Proofs.Baseline

namespace Discv5.ShellClose.Linux

abbrev Word := BitVec 64

def closed : Word := -1

/-- The number belongs to the process descriptor table. The identity distinguishes
the owned socket from any future use of the same number. -/
structure Socket where
  fd : Word
  identity : Nat
  deriving DecidableEq

abbrev DescriptorTable := Word → Option Nat

def slot : Option Socket → Word
  | none => closed
  | some socket => socket.fd

/-- The context owns a live descriptor for its blocking datagram socket. The
context serializes operations and has no outstanding kernel borrow of its bytes. -/
def Owns (table : DescriptorTable) : Option Socket → Prop
  | none => True
  | some socket => socket.fd.toNat < 2^31 ∧ table socket.fd = some socket.identity

inductive Action where
  | close (socket : Socket)
  deriving DecidableEq

def next : Option Socket → Option Action
  | none => none
  | some socket => some (.close socket)

/-- Raw return from a dispatched close on a valid descriptor. The file table
entry is detached even when the subsequent close work reports an error. -/
inductive Completion where
  | ok
  | lateError (errno : Nat) (positive : 0 < errno) (bounded : errno ≤ 4095)

def Completion.status : Completion → Word
  | .ok => 0
  | .lateError errno .. => -BitVec.ofNat 64 errno

def release (table : DescriptorTable) (socket : Socket) : DescriptorTable :=
  fun fd => if fd = socket.fd then none else table fd

/-- Close carries the descriptor number and the identity of the resource
lent from the process table. It neither borrows nor accepts a user pointer. -/
abbrev Request := Socket

inductive Progress where
  | idle
  | issued (request : Request)
  | detached (request : Request)
  | completed (request : Request) (reply : Completion)

/-- The synchronous OS interaction, including its linearization point.
Peer descriptor updates may occur between these edges. A completion is
accepted only for the request that reached detach. -/
inductive NativeClose : Progress → DescriptorTable → Progress → DescriptorTable → Prop
  | issue (socket : Socket) (table : DescriptorTable) (owned : Owns table (some socket)) :
    NativeClose .idle table (.issued socket) table
  | detach (socket : Socket) (table : DescriptorTable) (owned : Owns table (some socket)) :
    NativeClose (.issued socket) table (.detached socket) (release table socket)
  | complete (socket : Socket) (table : DescriptorTable) (reply : Completion)
      (detached : table socket.fd ≠ some socket.identity) :
    NativeClose (.detached socket) table (.completed socket reply) table

def pendingContextAccesses (_ : Progress) : List Word := []

def pendingOperation : Progress → Option Request
  | .issued socket | .detached socket => some socket
  | .idle | .completed .. => none

def replace (table : DescriptorTable) (fd : Word) (value : Option Nat) : DescriptorTable :=
  fun current => if current = fd then value else table current

/-- Peer operations may edit an unrelated descriptor while we own ours.
After detach, peers may also allocate the just-freed descriptor number,
with a distinct incarnation. -/
def PeerMayReplace (p : Progress) (fd : Word) (value : Option Nat) : Prop :=
  match p with
  | .idle => True
  | .issued socket => fd ≠ socket.fd
  | .detached socket | .completed socket _ => fd = socket.fd → value ≠ some socket.identity

theorem detach_commutes (table : DescriptorTable) (socket : Socket)
    (fd : Word) (value : Option Nat) (permitted : PeerMayReplace (.issued socket) fd value) :
    release (replace table fd value) socket = replace (release table socket) fd value := by
  funext i
  by_cases own : i = socket.fd <;> by_cases peer : i = fd
  · exact False.elim (permitted (peer.symm.trans own))
  all_goals simp [release, replace, own, peer, show fd ≠ socket.fd from permitted, show socket.fd ≠ fd from Ne.symm permitted]

theorem detach_keeps_peer (table : DescriptorTable) (socket : Socket)
    (fd : Word) (value : Option Nat) (permitted : PeerMayReplace (.issued socket) fd value)
    (owned : Owns table (some socket)) : Owns (replace table fd value) (some socket) := by
  exact ⟨owned.1, (if_neg (Ne.symm permitted)).trans owned.2⟩

theorem after_detach_reuse (table : DescriptorTable) (socket : Socket) (fd : Word)
    (value : Option Nat) (permitted : PeerMayReplace (.detached socket) fd value) (reply : Completion) :
    NativeClose (.detached socket) (replace (release table socket) fd value)
      (.completed socket reply) (replace (release table socket) fd value) ∧
    (fd = socket.fd → replace (release table socket) fd value socket.fd = value) := by
  constructor
  · apply NativeClose.complete
    by_cases same : fd = socket.fd
    · simpa only [replace, same, if_true] using permitted same
    · simp [replace, release, Ne.symm same]
  · intro same
    simp [replace, same]

structure Result where
  slot : Word
  status : Word
  table : DescriptorTable
  pendingContextAccesses : List Word

/-- The target operation transfers no caller context pointer to Linux. This
postcondition concerns the owned descriptor rather than deferred kernel cleanup
of an open file description or reuse of the number by another owner. -/
def reference (table : DescriptorTable) (action : Option Action) : Result :=
  ⟨closed, 0, match action with
    | none => table
    | some (.close socket) => release table socket, []⟩

/-- Other well-formed owners may perform operations on their own descriptor
entries before or after detach. In particular later updates may reuse the number. -/
def Independent (owned : Option Socket) (before after : DescriptorTable) : Prop :=
  ∀ socket, owned = some socket → before socket.fd = after socket.fd

theorem release_other (table : DescriptorTable) (socket : Socket) (fd : Word)
    (different : fd ≠ socket.fd) : release table socket fd = table fd := if_neg different

theorem release_owned (table : DescriptorTable) (socket : Socket) :
    release table socket socket.fd = none := if_pos rfl

end Discv5.ShellClose.Linux
