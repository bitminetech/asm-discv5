import ImportedProofs.Discv5SendMessage.Continuity

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (SameBytes)
open Layout (atOffset)

variable {l : Layout} {i : Input} {m n t : Memory} {code : Address → Prop}
    {off size j : Nat} {d : DrawSite} {x : Word} {writes : Address → Prop}

def CodeSeparate (l : Layout) (code : Address → Prop) : Prop :=
  ∀ q, code q → ¬privateArea l q

theorem CodeSeparate.text (sep : CodeSeparate l code) : Layout.TextSeparate l code :=
  fun q h => ⟨fun st => sep q h (.inl st),fun sc => sep q h (.inr (.inr (.inl sc)))⟩

structure Preserved (l : Layout) (code : Address → Prop) (m n : Memory) : Prop where
  saved : SameBytes m n l.savedArea
  image : ∀ a, code a → n.read8 a = m.read8 a

theorem Preserved.trans (a : Preserved l code m n) (b : Preserved l code n t) :
    Preserved l code m t := ⟨a.saved.trans b.saved,fun q h => (b.image q h).trans (a.image q h)⟩

def allowed (l : Layout) (q : Address) : Prop :=
  l.frame.stack.Contains q ∨ l.stateArea.Contains q ∨ l.scratch.Contains q ∨ l.actions.Contains q

theorem preserved (v : l.Valid i) (sep : CodeSeparate l code)
    (effect : Changes (scope l code).protected m n writes)
    (bound : ∀ q, writes q → allowed l q) : Preserved l code m n := by
  have sub := Layout.saved_stack v
  constructor
  · apply effect.agree sub.1 (fun q h => .inr (.inl (sub.2 q h)))
    intro q h w
    rcases bound q w with stack|state|scratch|actions
    · exact Layout.saved_child v q ⟨h,stack⟩
    · exact v.stackState q ⟨sub.2 q h,state⟩
    · exact v.stackScratch q ⟨sub.2 q h,scratch⟩
    · exact v.stackActions q ⟨sub.2 q h,actions⟩
  · intro q h
    apply effect q (.inl h)
    intro w
    apply sep q h
    exact (bound q w).imp ((Layout.frame_stack v).2 q) id

theorem DrawEffect.preserves (v : l.Valid i) (sep : CodeSeparate l code)
    (run : DrawEffect l i code m n d x) : Preserved l code m n := by
  apply preserved v sep run.frame
  rintro q (stack|cursor|out)
  · exact .inl stack
  · exact .inr (.inl ((Layout.cursor_inside v).2 q cursor))
  · exact .inr (.inr (.inl ((draw_area v d).2 q out)))

theorem Stamped.preserves (v : l.Valid i) (sep : CodeSeparate l code) (fit : j < 256)
    (run : Stamped l i j code m n) : Preserved l code m n :=
  preserved v sep run.frame
    (fun q h => .inr (.inl ((Layout.session_inside v).2 q (edit_inside v fit h))))

theorem encoder_preserves {count : Word} (v : l.Valid i)
    (run : EncoderResult l i count (encoderLoan l code) m n x) : Preserved l code m n :=
  ⟨Layout.saved_encoder v run,fun q h => run.shared q (.inl (.inl h))⟩

theorem call_stack (v : l.Valid i) (sep : CodeSeparate l code)
    (step : Changes (scope l code).protected m n l.frame.stack.Contains) :
    DataSame l m n ∧ Preserved l code m n :=
  ⟨stack_keeps v (step.widen (Layout.frame_stack v).2),preserved v sep step (fun _ h => .inl h)⟩

theorem field_write (v : l.Valid i) (sep : CodeSeparate l code)
    (fit : off + size ≤ 65536) (pos : 0 < size)
    (step : Changes (scope l code).protected m n
      (fun q => l.frame.stack.Contains q ∨ (atOffset l.scratch off size).Contains q)) :
    ScratchOnly l m n off size ∧ Preserved l code m n := by
  refine ⟨scratch_only v fit pos step,preserved v sep step ?_⟩
  rintro q (stack|h)
  · exact .inl stack
  · exact .inr (.inr (.inl ((offset_within v.scratch.1 (fit.trans v.room) pos).2 q h)))

theorem field_header (v : l.Valid i) (fit : off+24 ≤ 65536) (code : Address → Prop) :
    ∀ q, HeaderAt (l.scratch.base + BitVec.ofNat 64 off) q → (scope l code).protected q := by
  have sub := offset_within v.scratch.1 (fit.trans v.room) (by decide)
  exact fun q h => .inr (.inr (.inr (.inl (sub.2 q (header_inside sub.1 (Nat.le_refl 24) q h)))))

theorem header_write (v : l.Valid i) (sep : CodeSeparate l code)
    (fit : off+24 ≤ 65536) {cap count : Nat}
    (run : HeaderEffect (scope l code).protected m n (l.scratch.base+BitVec.ofNat 64 off) cap count) :
    ScratchOnly l m n off 24 ∧ Preserved l code m n := by
  have sub := offset_within v.scratch.1 (fit.trans v.room) (by decide)
  apply field_write v sep fit (by decide)
  exact run.frame.widen (fun q h => .inr (header_inside sub.1 (Nat.le_refl 24) q h))

theorem flag_write (v : l.Valid i) (sep : CodeSeparate l code)
    (run : WordEffect (scope l code).protected m n (l.header.base+32) 0) :
    ScratchOnly l m n 1232 8 ∧ Preserved l code m n := by
  have room := v.room
  have sub := offset_within (off := 1232) (n := 8) v.scratch.1 (by omega) (by decide)
  rw [flag_addr] at run
  apply field_write v sep (by decide) (by decide)
  apply run.frame.widen
  rintro _ ⟨j,hj,rfl⟩
  exact .inr (Crypto.ARM64.Imported.caller_region_contains_offset _ sub.1 _ hj)

end Discv5.SendMessage
