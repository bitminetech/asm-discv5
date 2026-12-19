import ImportedProofs.Discv5OnHandshake.RecordFrame

namespace Discv5.OnAddNode.Handshake

open Discv5.Baseline

/-- NodeAdd reads the embedded record directly. The alignment gap following
    byte 323 and the packet's other header fields are outside this loan. -/
structure Layout where
  target : Target
  workspace : Region
  state : Address
  sp : Address
  wire : ByteArray

namespace Layout

def stateRegion (l : Layout) : Region := ⟨l.state,245392⟩
def header (l : Layout) : Region := ⟨l.state,2096⟩
def table (l : Layout) := window l.state 2096 (442*448)
def timer (l : Layout) := window l.state 168 8

def context (l : Layout) : Region := ⟨l.workspace.base,32⟩
def output (l : Layout) := window l.workspace.base 2264 3208
def record (l : Layout) := window l.workspace.base 336 324
def recordData (l : Layout) := window l.workspace.base (336+24) l.wire.size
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
  stateValid : l.stateRegion.Valid
  stateAligned : l.state.toNat % 8 = 0
  stackRoom : l.target.below ≤ l.sp.toNat
  stackAligned : l.sp.toNat % 16 = l.target.linkBytes
  workspaceState : l.workspace.Disjoint l.stateRegion
  workspaceStack : l.workspace.Disjoint l.stack
  stateStack : l.stateRegion.Disjoint l.stack

variable {l : Layout} (v : l.Valid)
include v

theorem context_inside : Inside l.context l.workspace := by
  simpa [window, context] using window_inside v.workspaceValid (off := 0) (n := 32)
    (by have := v.workspaceRoom; omega) (by have := v.workspaceRoom; omega)

theorem output_inside : Inside l.output l.workspace :=
  window_inside v.workspaceValid (by have := v.workspaceRoom; omega) (by have := v.workspaceRoom; omega)

theorem record_inside : Inside l.record l.workspace :=
  window_inside v.workspaceValid (by have := v.workspaceRoom; omega) (by have := v.workspaceRoom; omega)

theorem decoder_inside : Inside l.decoder l.workspace :=
  window_inside v.workspaceValid (by have := v.workspaceRoom; omega) (by have := v.workspaceRoom; omega)

theorem record_payload (small : l.wire.size ≤ 300) : Inside l.recordData l.record := by
  have h := window_inside (record_inside v).1 (off := 24) (n := l.wire.size)
    (by change 24 < 324; decide) (by change 24 + _ ≤ 324; omega)
  simpa only [window, record, recordData, BitVec.ofNat_add, BitVec.add_assoc] using h

theorem table_inside : Inside l.table l.stateRegion :=
  window_inside v.stateValid (by simp [stateRegion]) (by simp [stateRegion])

theorem timer_inside : Inside l.timer l.stateRegion :=
  window_inside v.stateValid (by simp [stateRegion]) (by simp [stateRegion])

theorem record_data_inside (small : l.wire.size ≤ 300) : Inside l.recordData l.workspace :=
  (record_payload v small).trans (record_inside v)

theorem aligned : l.output.base.toNat % 8 = 0 ∧ l.record.base.toNat % 8 = 0 ∧
    l.decoder.base.toNat % 8 = 0 := by
  have room := v.workspaceRoom
  have addr := v.workspaceAligned
  unfold output record decoder window
  simp only [window_base v.workspaceValid (off := 2264) (by omega),
    window_base v.workspaceValid (off := 336) (by omega),
    window_base v.workspaceValid (off := 13536) (by omega)]
  omega

theorem child_sp : l.childSP.toNat =
    l.sp.toNat - (l.target.localBytes + l.target.linkBytes) := by
  have room := v.stackRoom
  unfold Target.below at room
  exact below_base (by omega)

theorem child_alignment : l.childSP.toNat % 16 = l.target.linkBytes := by
  have align := v.stackAligned
  have room := v.stackRoom
  rw [child_sp v]
  cases e : l.target <;> rw [e] at room align <;>
    simp only [Target.below, Target.localBytes, Target.linkBytes, Target.decoderBytes] at * <;> omega

theorem stack_partition :
    Inside l.saved l.stack ∧ Inside l.link l.stack ∧ Inside l.decoderStack l.stack ∧
    Inside l.nodeStack l.decoderStack ∧ l.decoderStack.Disjoint l.link ∧
    l.decoderStack.Disjoint l.saved ∧ l.link.Disjoint l.saved := by
  have room := v.stackRoom
  have child := child_sp v
  have sub : l.target.nodeBytes ≤ l.target.decoderBytes := by cases l.target <;> decide
  have fit := l.sp.isLt
  unfold Target.below at room
  have save := below_base (sp := l.sp) (n := l.target.localBytes) (by omega)
  have low := below_base v.stackRoom
  unfold Target.below at low
  have dec := below_base (sp := l.childSP) (n := l.target.decoderBytes) (by omega)
  have node := below_base (sp := l.childSP) (n := l.target.nodeBytes) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ends_before ?_, ends_before ?_, ends_before ?_⟩
  all_goals
    simp only [saved, stack, belowSP, link, decoderStack, nodeStack, Inside, Region.Valid,
      Region.Contains, dec, node, save, low, child, Target.below]
    first | omega | exact ⟨by omega, fun a h => by omega⟩

end Layout
end Discv5.OnAddNode.Handshake
