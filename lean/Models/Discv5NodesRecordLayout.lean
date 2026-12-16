import Models.Discv5OnAddNodeLayout
import Reference.Discv5CandidateFind
import EthLib.Serialization.Rlp.Item

namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (Target window belowSP)
open Discv5.Reference.CandidateFind (lookupSize)

/-- The Intel prologue makes six saves and reserves three local words.
Its own return address belongs to the caller's frame. -/
def frameBytes : Target → Nat
  | .x86_64 => 72
  | t => t.localBytes

def depth (t : Target) := frameBytes t + t.linkBytes + t.decoderBytes

structure Layout where
  target : Target
  workspace : Region
  actions : Region
  state : Address
  sp : Address
  requestIndex : Nat
  lookupIndex : Option Nat
  descriptor : EthLib.Serialization.Rlp.Item
  itemOffset : Nat
  messageSize : Nat

namespace Layout

def stateRegion (l : Layout) : Region := ⟨l.state,245392⟩
def header (l : Layout) : Region := ⟨l.state,2096⟩
def table (l : Layout) := window l.state 2096 (442*448)
def request (l : Layout) := window l.state (233136 + 152*l.requestIndex) 152
def lookupSlot (l : Layout) (idx : Nat) := window l.state (238000 + lookupSize*idx) lookupSize
def lookup (l : Layout) : Address := (l.lookupIndex.map fun idx => (l.lookupSlot idx).base).getD 0
def found (l : Layout) := window l.lookup 40 8
def candidates (l : Layout) := window l.lookup 48 (lookupSize-48)

def context (l : Layout) : Region := ⟨l.workspace.base,32⟩
def output (l : Layout) := window l.workspace.base 2264 3208
def message (l : Layout) := window l.workspace.base 9408 l.messageSize
def record (l : Layout) := window l.workspace.base 10688 328
def view (l : Layout) := window l.workspace.base 13168 104
def decoder (l : Layout) := window l.workspace.base 13536 10240
def items (l : Layout) := window l.workspace.base 23776 (24 + 32*1280)
def item (l : Layout) := window l.items.base l.itemOffset 32

def stack (l : Layout) := belowSP l.sp (depth l.target)
def saved (l : Layout) := belowSP l.sp (frameBytes l.target)
def childSP (l : Layout) := l.sp - BitVec.ofNat 64 (frameBytes l.target + l.target.linkBytes)
def link (l : Layout) : Region := ⟨l.childSP,l.target.linkBytes⟩
def childStack (l : Layout) := belowSP l.childSP l.target.decoderBytes

/-- The request and optional lookup are slots in the supplied state. The
item offset includes the Items header. None of the child grants is derived
from an untrusted item length. -/
structure Valid (l : Layout) : Prop where
  workspaceValid : l.workspace.Valid
  workspaceRoom : 65536 ≤ l.workspace.size
  workspaceAligned : l.workspace.base.toNat % 8 = 0
  stateValid : l.stateRegion.Valid
  stateAligned : l.state.toNat % 8 = 0
  actionsValid : l.actions.Valid
  actionsRoom : 24 ≤ l.actions.size
  actionsAligned : l.actions.base.toNat % 8 = 0
  actionsSize : l.actions.size % 8 = 0
  stateWorkspace : l.stateRegion.Disjoint l.workspace
  stateActions : l.stateRegion.Disjoint l.actions
  workspaceActions : l.workspace.Disjoint l.actions
  stateStack : l.stateRegion.Disjoint l.stack
  workspaceStack : l.workspace.Disjoint l.stack
  actionsStack : l.actions.Disjoint l.stack
  stackRoom : depth l.target ≤ l.sp.toNat
  stackAligned : l.sp.toNat % 16 = l.target.linkBytes
  requestBound : l.requestIndex < 32
  lookupBound : ∀ i, l.lookupIndex = some i → i < 4
  itemHeader : 24 ≤ l.itemOffset
  itemRoom : l.itemOffset + 32 ≤ l.items.size
  itemAligned : l.itemOffset % 8 = 0
  messageRoom : l.messageSize ≤ 1280

end Layout
end Discv5.NodesRecord
