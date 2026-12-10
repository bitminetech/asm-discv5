import Reference.Discv5ShellCloseLinux

namespace Discv5.ShellClose.MacOS

open Discv5.ShellClose.Linux (Word Socket DescriptorTable Owns closed release slot replace)

/-- Darwin's libSystem close$NOCANCEL returns C int. A late kernel error uses
thread-local errno and returns -1 after the descriptor has been detached. -/
inductive Completion where
  | ok
  | lateError (errno : BitVec 32) (nonzero : errno ≠ 0)

def Completion.result : Completion → BitVec 32
  | .ok => 0
  | .lateError .. => -1

def Completion.errno (before : BitVec 32) : Completion → BitVec 32
  | .ok => before
  | .lateError code _ => code

inductive Stage where
  | idle
  | issued (socket : Socket)
  | detached (socket : Socket)
  | returned (socket : Socket) (result : Completion)

/-- The named noncancelable entry reaches the descriptor lookup without a
pthread cancellation check. The live, library-owned UDP descriptor is unguarded.
The descriptor is detached before dropping the file reference, which produces
the final native result. No caller context pointer enters this interaction. -/
inductive Close : Stage → DescriptorTable → Stage → DescriptorTable → Prop
  | issue (socket : Socket) (table : DescriptorTable) (owns : Owns table (some socket)) :
    Close .idle table (.issued socket) table
  | detach (socket : Socket) (table : DescriptorTable) (owns : Owns table (some socket)) :
    Close (.issued socket) table (.detached socket) (release table socket)
  | complete (socket : Socket) (table : DescriptorTable) (result : Completion)
      (detached : table socket.fd ≠ some socket.identity) :
    Close (.detached socket) table (.returned socket result) table

def pending : Stage → Option Socket
  | .issued socket | .detached socket => some socket
  | .idle | .returned .. => none

def contextBorrow (_ : Stage) : List Word := []

def peerMayReplace (stage : Stage) (fd : Word) (identity : Option Nat) : Prop :=
  match stage with
  | .idle => True
  | .issued socket => fd ≠ socket.fd
  | .detached socket | .returned socket _ => fd = socket.fd → identity ≠ some socket.identity

theorem detach_commutes (table : DescriptorTable) (socket : Socket) (fd : Word)
    (identity : Option Nat) (ok : peerMayReplace (.issued socket) fd identity) :
    release (replace table fd identity) socket = replace (release table socket) fd identity :=
  Discv5.ShellClose.Linux.detach_commutes table socket fd identity ok

theorem complete_keeps_reuse (table : DescriptorTable) (socket : Socket) (fd : Word)
    (identity : Option Nat) (ok : peerMayReplace (.detached socket) fd identity) (result : Completion) :
    Close (.detached socket) (replace (release table socket) fd identity)
      (.returned socket result) (replace (release table socket) fd identity) ∧
    (fd = socket.fd → replace (release table socket) fd identity socket.fd = identity) := by
  constructor
  · apply Close.complete
    by_cases same : fd = socket.fd
    · simpa only [replace, same, if_true] using ok same
    · simp [replace, release, Ne.symm same]
  · intro same
    simp [replace, same]

structure Result where
  status : Word
  slot : Word
  table : DescriptorTable
  contextBorrow : List Word

def reference (table : DescriptorTable) (socket : Option Socket) : Result :=
  ⟨0, closed, socket.elim table (release table), []⟩

/-- The same named target is obtained whether the loader prebinds the import
or the first user reaches dyld via the linker-generated helper. -/
inductive Binding where
  | unresolved
  | resolved
  deriving DecidableEq

def Binding.address (helper target : Word) : Binding → Word
  | .unresolved => helper
  | .resolved => target

/-- Dyld may have resolved the slot on another thread before this caller
reaches the binder. Both paths write the same executable function address. -/
inductive Resolve : Binding → Binding → Prop
  | first : Resolve .unresolved .resolved
  | raced : Resolve .resolved .resolved

theorem Resolve.unique {before after : Binding} (step : Resolve before after) :
    after = .resolved := by cases step <;> rfl

end Discv5.ShellClose.MacOS
