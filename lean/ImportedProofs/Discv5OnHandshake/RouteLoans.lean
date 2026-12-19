import ImportedProofs.Discv5OnHandshake.RouteLayout

namespace Discv5.OnAddNode.Handshake.Layout

open Discv5.Baseline

def enrHead (l : Layout) : Region := ⟨l.output.base,128⟩
def recordHead (l : Layout) : Region := ⟨l.record.base,24⟩

def nodeInputs (l : Layout) :=
  [l.context, l.enrHead, l.recordHead, l.recordData, l.nodeStack, l.link]
def nodeOutputs (l : Layout) := [l.table, l.timer]
def nodeReads (l : Layout) :=
  [l.nodeStack, l.link, l.context, l.enrHead, l.recordHead, l.recordData, l.header, l.table]
def nodeWrites (l : Layout) := [l.nodeStack, l.table, l.timer]

variable {l : Layout} (v : l.Valid)
include v

theorem node_inside : Inside l.nodeStack l.stack :=
  (stack_partition v).2.2.2.1.trans (stack_partition v).2.2.1

theorem node_room : l.target.nodeBytes ≤ l.childSP.toNat := by
  have room := v.stackRoom
  have sub : l.target.nodeBytes ≤ l.target.decoderBytes := by cases l.target <;> decide
  unfold Target.below at room
  rw [child_sp v]
  omega

theorem state_room : l.state.toNat + 2096 + 442*448 ≤ 2^64 := by
  have room : l.state.toNat + 245392 ≤ 2^64 := v.stateValid
  omega

private theorem data_inside (small : l.wire.size ≤ 300) :
    ∀ r ∈ [l.context,l.enrHead,l.recordHead,l.recordData], Inside r l.workspace := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact context_inside v
  · apply Inside.trans _ (output_inside v)
    simpa only [window, BitVec.add_zero, enrHead] using
      window_inside (output_inside v).1 (off := 0) (n := 128) (by simp [output,window]) (by simp [output,window])
  · apply Inside.trans _ (record_inside v)
    simpa only [window, BitVec.add_zero, recordHead] using
      window_inside (record_inside v).1 (off := 0) (n := 24) (by simp [record,window]) (by simp [record,window])
  · exact record_data_inside v small

theorem header_inside : Inside l.header l.stateRegion := by
  simpa only [window, BitVec.add_zero, header, stateRegion] using
    window_inside v.stateValid (off := 0) (n := 2096) (by simp [stateRegion]) (by simp [stateRegion])

theorem read_inside (small : l.wire.size ≤ 300) {r : Region} (h : r ∈ l.nodeReads) :
    Inside r l.stack ∨ Inside r l.workspace ∨ Inside r l.stateRegion := by
  change r ∈ l.nodeStack :: l.link :: ([l.context,l.enrHead,l.recordHead,l.recordData] ++
    [l.header,l.table]) at h
  rw [List.mem_cons,List.mem_cons,List.mem_append] at h
  rcases h with rfl | rfl | h | h
  · exact .inl (node_inside v)
  · exact .inl (stack_partition v).2.1
  · exact .inr (.inl (data_inside v small r h))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .inr (.inr (header_inside v))
    · exact .inr (.inr (table_inside v))

theorem output_state {r : Region} (h : r ∈ l.nodeOutputs) : Inside r l.stateRegion := by
  simp only [nodeOutputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact table_inside v
  · exact timer_inside v

theorem write_inside {r : Region} (h : r ∈ l.nodeWrites) :
    Inside r l.stack ∨ Inside r l.stateRegion := by
  rcases List.mem_cons.mp h with rfl | h
  · exact .inl (node_inside v)
  · exact .inr (output_state v h)

theorem node_payload_apart (small : l.wire.size ≤ 300) : l.nodeStack.Disjoint l.recordData :=
  (node_inside v).apart (record_data_inside v small) (opposite v.workspaceStack)

theorem node_tail_apart (small : l.wire.size ≤ 300) {r : Region}
    (h : r ∈ l.nodeReads.tail) : l.nodeStack.Disjoint r := by
  change r ∈ l.link :: ([l.context,l.enrHead,l.recordHead,l.recordData] ++
    [l.header,l.table]) at h
  rw [List.mem_cons,List.mem_append] at h
  rcases h with rfl | h | h
  · exact fun a hit => (stack_partition v).2.2.2.2.1 a ((stack_partition v).2.2.2.1.2 a hit)
  · exact (node_inside v).apart (data_inside v small r h) (opposite v.workspaceStack)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact (node_inside v).apart (header_inside v) (opposite v.stateStack)
    · exact (node_inside v).apart (table_inside v) (opposite v.stateStack)

theorem node_read_apart (small : l.wire.size ≤ 300) {r : Region}
    (h : r ∈ l.nodeReads) (ne : r ≠ l.nodeStack) : l.nodeStack.Disjoint r :=
  node_tail_apart v small ((List.mem_cons.mp h).resolve_left ne)

theorem node_output_apart (small : l.wire.size ≤ 300) {r t : Region}
    (h : r ∈ l.nodeOutputs) (i : t ∈ l.nodeInputs) : r.Disjoint t := by
  change t ∈ [l.context,l.enrHead,l.recordHead,l.recordData] ++ [l.nodeStack,l.link] at i
  rcases List.mem_append.mp i with i | i
  · exact (output_state v h).apart (data_inside v small t i) (opposite v.workspaceState)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl
  · exact (output_state v h).apart (node_inside v) v.stateStack
  · exact (output_state v h).apart (stack_partition v).2.1 v.stateStack

omit v in
theorem reads_without_link (l : Layout) :
    [l.nodeStack,l.context,l.enrHead,l.recordHead,l.recordData,l.header,l.table] ⊆ l.nodeReads := by
  intro r h
  rcases List.mem_cons.mp h with eq | h
  · exact List.mem_cons.mpr (.inl eq)
  · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr h)))

omit v in
theorem inputs_without_link (l : Layout) :
    [l.context,l.enrHead,l.recordHead,l.recordData,l.nodeStack] ⊆ l.nodeInputs := by
  exact List.subset_append_left _ [l.link]

theorem node_read_valid (small : l.wire.size ≤ 300) {r : Region} (h : r ∈ l.nodeReads) :
    r.Valid := by
  rcases read_inside v small h with hi | hi | hi <;> exact hi.1

theorem node_write_valid {r : Region} (h : r ∈ l.nodeWrites) : r.Valid := by
  rcases write_inside v h with hi | hi <;> exact hi.1

theorem node_preserved {r : Region} {a : Address} (h : r ∈ l.nodeWrites)
    (stack : ¬l.stack.Contains a) (state : ¬l.stateRegion.Contains a) : ¬r.Contains a := by
  intro hit
  rcases write_inside v h with hi | hi
  · exact stack (hi.2 a hit)
  · exact state (hi.2 a hit)

theorem node_stack_text {r : Region} (text : l.stack.Disjoint r) :
    l.nodeStack.Disjoint r := fun a hit => text a ((node_inside v).2 a hit)

theorem node_output_text {o r : Region} (output : o ∈ l.nodeOutputs) (text : l.stateRegion.Disjoint r) :
    o.Disjoint r := fun a hit => text a ((output_state v output).2 a hit)

omit v in
theorem node_data_base : l.record.base + 24#64 = l.recordData.base := by
  simp only [record,recordData,window,BitVec.ofNat_add,BitVec.add_assoc]

end Discv5.OnAddNode.Handshake.Layout
