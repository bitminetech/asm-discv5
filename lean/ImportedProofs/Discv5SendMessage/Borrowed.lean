import ImportedProofs.Discv5SendMessage.Hit

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

variable {l : Layout} {i : Input} {m n t : Memory} {code : Address → Prop}
    {off size : Nat} {start : Word} {d : DrawSite}

def workPrefix (l : Layout) := atOffset l.scratch 0 208
def requestArea (l : Layout) := atOffset l.stateArea 233136 (152*32)

structure Borrowed (l : Layout) (m n : Memory) : Prop where
  prefixBytes : SameBytes m n (workPrefix l)
  requests : SameBytes m n (requestArea l)
  queue : SameBytes m n l.actions

theorem request_regions (v : l.Valid i) :
    Within (requestArea l) l.stateArea ∧ l.cursor.Disjoint (requestArea l) ∧
    l.sessionArea.Disjoint (requestArea l) := by
  have room : 233136+152*32 ≤ l.stateArea.bytes := by change _ ≤ 245392; decide
  exact ⟨offset_within v.state.1 room (by decide),
    offsets_apart v.state.1 (by decide) room (by decide) (by decide),
    offsets_apart v.state.1 (by decide) room (by decide) (by decide)⟩

theorem Borrowed.trans (first : Borrowed l m n) (second : Borrowed l n t) : Borrowed l m t :=
  ⟨first.prefixBytes.trans second.prefixBytes,first.requests.trans second.requests,
    first.queue.trans second.queue⟩

theorem ScratchOnly.borrowed (v : l.Valid i) (run : ScratchOnly l m n off size)
    (before : 208 ≤ off) (fit : off + size ≤ 65536) (pos : 0 < size) : Borrowed l m n :=
  ⟨run.scratch.keeps v fit pos (by decide) (by decide) (.inr before),
    run.state.inside (request_regions v).1,run.actions⟩

theorem DrawEffect.borrowed (v : l.Valid i) (run : DrawEffect l i code m n d start) :
    Borrowed l m n := by
  have before : 208 ≤ d.offset := by cases d <;> decide
  have area := request_regions v
  exact ⟨(run.scratch v).keeps v (draw_size d).2.2 (draw_size d).1
    (by decide) (by decide) (.inr before),run.generated.unchanged area.1 area.2.1,run.actions v⟩

theorem Stamped.borrowed (v : l.Valid i) {j : Nat} (bound : j < 256) (run : Stamped l i j code m n) :
    Borrowed l m n := by
  have before := v.room
  have area := request_regions v
  exact ⟨run.scratch.slice (off := 0) (len := 208) (by omega),
    run.session.keeps area.1 (fun q h write => area.2.2 q ⟨edit_inside v bound write,h⟩),run.queue⟩

theorem request_field (same : SameBytes m n (requestArea l))
    {j k : Nat} (fit : j < 32) (room : k+32 ≤ 152) :
    SameBytes m n (atOffset l.stateArea (233136+152*j+k) 32) := by
  have span := same.slice (off := 152*j+k) (len := 32) (by change _ ≤ 152*32; omega)
  simpa only [requestArea,atOffset,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc] using span

theorem work_field (same : SameBytes m n (workPrefix l)) {k len : Nat} (room : k+len ≤ 208) :
    SameBytes m n (atOffset l.scratch k len) := by
  have span := same.slice (off := k) (len := len) room
  simpa only [workPrefix,atOffset,BitVec.add_assoc,← BitVec.ofNat_add,Nat.zero_add] using span

theorem Borrowed.endpoint (same : Borrowed l m n) : SameBytes m n l.endpoint := by
  unfold Layout.endpoint
  cases l.origin with
  | reply => exact work_field same.prefixBytes (by decide)
  | request j => exact request_field same.requests j.isLt (by decide)

theorem Borrowed.target (same : Borrowed l m n) : SameBytes m n l.target := by
  unfold Layout.target
  cases l.origin with
  | reply => exact work_field same.prefixBytes (by decide)
  | request j => exact request_field (k := 0) same.requests j.isLt (by decide)

theorem Borrowed.inputs (v : l.Valid i) (same : Borrowed l m n) (source : Inputs m l i) :
    Queue n l i ∧ Bytes n l.target.base i.peer.toList ∧
    n.read64 (l.scratch.base+8) = l.state ∧ n.read64 (l.scratch.base+24) = i.now := by
  have enough : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have address (k : Nat) (room : k+8 ≤ 208) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    (work_field same.prefixBytes room).first (Nat.le_refl 8)
  have size : l.endpoint.bytes = 32 := by unfold Layout.endpoint; cases l.origin <;> rfl
  refine ⟨⟨(address 16 (by decide)).trans source.queue.ptr,
    (same.queue.first (by omega)).trans source.queue.capacity,
    (same.queue.word 16 enough).trans source.queue.used,
    fun k => (same.endpoint.octet k.val (by rw [size]; exact k.isLt)).trans (source.queue.endpoint k)⟩,
    same.target.initial_bytes ?_ source.peer,(address 8 (by decide)).trans source.state,
    (address 24 (by decide)).trans source.now⟩
  have target : l.target.bytes = 32 := by unfold Layout.target; cases l.origin <;> rfl
  simp [target]

end Discv5.SendMessage
