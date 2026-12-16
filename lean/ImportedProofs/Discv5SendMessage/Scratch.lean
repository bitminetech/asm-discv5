import ImportedProofs.Discv5SendMessage.RandomArea

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)
open Layout (atOffset)

variable {l : Layout} {i : Input} {m n t : Memory} {code : Address → Prop}
    {off size a len : Nat} {d : DrawSite} {x : Word}

/-- Scratch writes are checked independently of portable state and stack
    writes. All ranges here are byte ranges, even for unaligned draws. -/
def ScratchWrite (l : Layout) (m n : Memory) (off size : Nat) :=
  Changes l.scratch.Contains m n (atOffset l.scratch off size).Contains

theorem ScratchWrite.same (stable : SameBytes m n l.scratch) :
    ScratchWrite l m n off size := fun q h _ => stable.byte q h

theorem ScratchWrite.keeps (step : ScratchWrite l m n off size) (v : l.Valid i)
    (fit : off + size ≤ 65536) (pos : 0 < size) (room : a + len ≤ 65536) (someBytes : 0 < len)
    (apart : off + size ≤ a ∨ a + len ≤ off) :
    SameBytes m n (atOffset l.scratch a len) := by
  have sub := offset_within v.scratch.1 (room.trans v.room) someBytes
  have sep : (atOffset l.scratch off size).Disjoint (atOffset l.scratch a len) := by
    rcases apart with before|afterRange
    · exact offsets_apart v.scratch.1 before (room.trans v.room) pos someBytes
    · exact disjoint_flip (offsets_apart v.scratch.1 afterRange (fit.trans v.room) someBytes pos)
  exact Changes.agree step sub.1 sub.2 (fun q h b => sep q ⟨b,h⟩)

theorem ScratchWrite.then_same (step : ScratchWrite l m n off size) (stable : SameBytes n t l.scratch) :
    ScratchWrite l m t off size :=
  Changes.trans step (ScratchWrite.same stable)

theorem ScratchWrite.before (stable : SameBytes m n l.scratch) (step : ScratchWrite l n t off size) :
    ScratchWrite l m t off size :=
  Changes.trans (ScratchWrite.same stable) step

theorem DrawEffect.scratch (run : DrawEffect l i code m n d x) (v : l.Valid i) :
    ScratchWrite l m n d.offset d.size := by
  intro q h away
  apply run.frame q (.inr (.inr (.inr (.inl h))))
  rintro (stack|counter|dst)
  · exact v.stackScratch q ⟨(Layout.frame_stack v).2 q stack,h⟩
  · exact v.stateScratch q ⟨(Layout.cursor_inside v).2 q counter,h⟩
  · exact away dst

theorem DrawEffect.actions (run : DrawEffect l i code m n d x) (v : l.Valid i) :
    SameBytes m n l.actions := by
  apply run.frame.agree v.actions.1 (fun _ h => .inr (.inr (.inr (.inr h))))
  rintro q h (stack|counter|dst)
  · exact v.stackActions q ⟨(Layout.frame_stack v).2 q stack,h⟩
  · exact v.stateActions q ⟨(Layout.cursor_inside v).2 q counter,h⟩
  · exact v.scratchActions q ⟨(draw_area v d).2 q dst,h⟩

structure ScratchOnly (l : Layout) (m n : Memory) (off size : Nat) : Prop where
  scratch : ScratchWrite l m n off size
  state : SameBytes m n l.stateArea
  actions : SameBytes m n l.actions

theorem scratch_only (v : l.Valid i) (fit : off + size ≤ 65536) (pos : 0 < size)
    (step : Changes (scope l code).protected m n
      (fun q => l.frame.stack.Contains q ∨ (atOffset l.scratch off size).Contains q)) :
    ScratchOnly l m n off size := by
  have sub := offset_within v.scratch.1 (fit.trans v.room) pos
  constructor
  · intro q h away
    apply step q (.inr (.inr (.inr (.inl h))))
    rintro (stack|write)
    · exact v.stackScratch q ⟨(Layout.frame_stack v).2 q stack,h⟩
    · exact away write
  · apply step.agree v.state.1 (writes_state l code)
    rintro q h (stack|write)
    · exact v.stackState q ⟨(Layout.frame_stack v).2 q stack,h⟩
    · exact v.stateScratch q ⟨h,sub.2 q write⟩
  · apply step.agree v.actions.1 (fun _ h => .inr (.inr (.inr (.inr h))))
    rintro q h (stack|write)
    · exact v.stackActions q ⟨(Layout.frame_stack v).2 q stack,h⟩
    · exact v.scratchActions q ⟨sub.2 q write,h⟩

theorem header_only (v : l.Valid i) (fit : off+24 ≤ 65536) {cap count : Nat}
    (run : HeaderEffect (scope l code).protected m n (l.scratch.base+BitVec.ofNat 64 off) cap count) :
    ScratchOnly l m n off 24 := by
  have inside := offset_within v.scratch.1 (fit.trans v.room) (by decide)
  apply scratch_only (code := code) v fit (by decide)
  exact run.frame.widen (fun q h => .inr (header_inside inside.1 (Nat.le_refl 24) q h))

end Discv5.SendMessage
