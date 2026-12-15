import Proofs.Baseline

namespace Discv5.OnAddNode

open Discv5.Baseline

/-- Native stack allowances below entry SP. On Intel the original return
slot belongs to the caller, and a nested CALL first pushes an eight-byte link. -/
inductive Target where
  | arm64 | x86_64 | riscv64
  deriving DecidableEq

namespace Target

def localBytes : Target → Nat
  | .arm64 => 96
  | .x86_64 => 56
  | .riscv64 => 112

def linkBytes : Target → Nat
  | .x86_64 => 8
  | _ => 0

def decoderBytes : Target → Nat
  | .arm64 => 1968
  | .x86_64 => 1920
  | .riscv64 => 2064

def nodeBytes : Target → Nat
  | .arm64 => 224
  | .x86_64 => 192
  | .riscv64 => 256

def below (t : Target) := t.localBytes + t.linkBytes + t.decoderBytes

def wrapperSteps : Target → Nat
  | .arm64 => 44
  | .x86_64 => 39
  | .riscv64 => 64

def copySteps (t : Target) (n : Nat) : Nat :=
  match t with
  | .arm64 => 6 * (n / 8) + 5 * (n % 8) + 4
  | .x86_64 => n + 4
  | .riscv64 => 7 * n + 2

def nodeSteps : Target → Nat
  | .arm64 => 215171
  | .x86_64 => 256970
  | .riscv64 => 250000

def stepLimit (t : Target) (decoderLimit : Nat) :=
  t.wrapperSteps + 2102 + decoderLimit + t.nodeSteps

end Target

def window (base : Address) (off n : Nat) : Region :=
  ⟨base + BitVec.ofNat 64 off, n⟩

def belowSP (sp : Address) (n : Nat) : Region := ⟨sp - BitVec.ofNat 64 n,n⟩

/-- The event and workspace extents come from independent grants. The
length is the actual data byte count and excludes event padding. -/
structure Layout where
  target : Target
  workspace : Region
  event : Region
  state : Address
  sp : Address
  wire : ByteArray

namespace Layout

def stateRegion (l : Layout) : Region := ⟨l.state,245392⟩
def header (l : Layout) : Region := ⟨l.state,2096⟩
def table (l : Layout) := window l.state 2096 (442*448)
def timer (l : Layout) := window l.state 168 8
def payload (l : Layout) := window l.event.base 24 l.wire.size

def context (l : Layout) : Region := ⟨l.workspace.base,32⟩
def output (l : Layout) := window l.workspace.base 2264 3208
def record (l : Layout) := window l.workspace.base 10688 328
def recordData (l : Layout) := window l.workspace.base (10688+24) l.wire.size
def decoder (l : Layout) := window l.workspace.base 13536 10240

def stack (l : Layout) := belowSP l.sp l.target.below
def saved (l : Layout) := belowSP l.sp l.target.localBytes
def childSP (l : Layout) := l.sp - BitVec.ofNat 64 (l.target.localBytes + l.target.linkBytes)
def link (l : Layout) : Region := ⟨l.childSP,l.target.linkBytes⟩
def decoderStack (l : Layout) := belowSP l.childSP l.target.decoderBytes
def nodeStack (l : Layout) := belowSP l.childSP l.target.nodeBytes

structure Valid (l : Layout) : Prop where
  workspaceValid : l.workspace.Valid
  workspaceRoom : 65536 ≤ l.workspace.size
  workspaceAligned : l.workspace.base.toNat % 8 = 0
  eventValid : l.event.Valid
  eventRoom : 24 + l.wire.size ≤ l.event.size
  eventSize : l.event.size % 8 = 0
  eventAligned : l.event.base.toNat % 8 = 0
  stateValid : l.stateRegion.Valid
  stateAligned : l.state.toNat % 8 = 0
  stackRoom : l.target.below ≤ l.sp.toNat
  stackAligned : l.sp.toNat % 16 = l.target.linkBytes
  workspaceEvent : l.workspace.Disjoint l.event
  workspaceState : l.workspace.Disjoint l.stateRegion
  workspaceStack : l.workspace.Disjoint l.stack
  stateEvent : l.stateRegion.Disjoint l.event
  stateStack : l.stateRegion.Disjoint l.stack
  eventStack : l.event.Disjoint l.stack

end Layout
end Discv5.OnAddNode
