import Models.Discv5OnAddNodeLayout

namespace Discv5.OnAddNode

open Discv5.Baseline

theorem Target.steps {t : Target} {n d total decoder node caller : Nat}
    (small : n ≤ 300) (c : caller ≤ t.wrapperSteps) (e : decoder ≤ d)
    (r : node ≤ t.nodeSteps) (sum : total ≤ caller + t.copySteps n + decoder + node) :
    total ≤ t.stepLimit d := by
  have bound : t.copySteps n ≤ 2102 := by cases t <;> simp only [copySteps] <;> omega
  unfold stepLimit
  omega

def Inside (r outer : Region) : Prop := r.Valid ∧ ∀ a, r.Contains a → outer.Contains a

theorem opposite {x y : Region} (h : x.Disjoint y) : y.Disjoint x :=
  fun p a b => h p b a

theorem Inside.apart {a b x y : Region} (left : Inside a x) (right : Inside b y)
    (sep : x.Disjoint y) : a.Disjoint b :=
  fun p h k => sep p (left.2 p h) (right.2 p k)

theorem Inside.trans {a b c : Region} (ab : Inside a b) (bc : Inside b c) : Inside a c :=
  ⟨ab.1, fun p h => bc.2 p (ab.2 p h)⟩

theorem ends_before {a b : Region} (lt : a.base.toNat + a.size ≤ b.base.toNat) :
    a.Disjoint b := by
  intro p left right
  unfold Region.Contains at left right
  omega

theorem window_base {r : Region} (valid : r.Valid) {off : Nat} (before : off < r.size) :
    (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
  unfold Region.Valid at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem window_inside {r : Region} (valid : r.Valid) {off n : Nat}
    (before : off < r.size) (endAt : off + n ≤ r.size) : Inside (window r.base off n) r := by
  have base := window_base valid before
  unfold Inside Region.Valid Region.Contains window
  unfold Region.Valid at valid
  simp only [base]
  constructor
  · omega
  · intro p h; omega

theorem below_base {sp : Address} {n : Nat} (room : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
  have fit := sp.isLt
  have eq : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 n).toNat ≤ sp.toNat; rw [eq]; exact room), eq]

namespace Layout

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
    (by change 24 < 328; decide) (by change 24 + _ ≤ 328; omega)
  simpa only [window, record, recordData, BitVec.ofNat_add, BitVec.add_assoc] using h

theorem event_payload : Inside l.payload l.event := by
  by_cases empty : l.wire.size = 0
  · refine ⟨?_, ?_⟩
    · change l.payload.base.toNat + l.wire.size ≤ 2^64
      rw [empty, Nat.add_zero]
      exact Nat.le_of_lt l.payload.base.isLt
    · intro a hit
      have top : a.toNat < l.payload.base.toNat + l.wire.size := hit.2
      have bottom := hit.1
      omega
  exact window_inside v.eventValid (by have := v.eventRoom; omega) v.eventRoom

theorem table_inside : Inside l.table l.stateRegion :=
  window_inside v.stateValid (by simp [stateRegion]) (by simp [stateRegion])

theorem timer_inside : Inside l.timer l.stateRegion :=
  window_inside v.stateValid (by simp [stateRegion]) (by simp [stateRegion])

theorem record_data_inside (small : l.wire.size ≤ 300) : Inside l.recordData l.workspace :=
  (record_payload v small).trans (record_inside v)

theorem copy_separate (small : l.wire.size ≤ 300) : l.payload.Disjoint l.recordData :=
  (event_payload v).apart (record_data_inside v small) (opposite v.workspaceEvent)

theorem source_count : (BitVec.ofNat 64 l.wire.size).toNat = l.wire.size := by
  have room := v.eventRoom
  have valid := v.eventValid
  unfold Region.Valid at valid
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem aligned : l.output.base.toNat % 8 = 0 ∧ l.record.base.toNat % 8 = 0 ∧
    l.decoder.base.toNat % 8 = 0 := by
  have room := v.workspaceRoom
  have addr := v.workspaceAligned
  unfold output record decoder window
  simp only [window_base v.workspaceValid (off := 2264) (by omega),
    window_base v.workspaceValid (off := 10688) (by omega),
    window_base v.workspaceValid (off := 13536) (by omega)]
  omega

theorem workspace_separation : l.context.Disjoint l.output ∧ l.context.Disjoint l.record ∧
    l.context.Disjoint l.decoder ∧ l.output.Disjoint l.record ∧ l.output.Disjoint l.decoder ∧
    l.record.Disjoint l.decoder := by
  have room := v.workspaceRoom
  unfold context output record decoder window
  refine ⟨ends_before ?_, ends_before ?_, ends_before ?_, ends_before ?_, ends_before ?_, ends_before ?_⟩
  all_goals
    simp only [window_base v.workspaceValid (off := 2264) (by omega),
      window_base v.workspaceValid (off := 10688) (by omega),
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
end Discv5.OnAddNode
