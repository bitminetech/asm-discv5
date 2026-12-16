import ImportedProofs.Discv5SendMessage.Opening

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region BorrowScope)
open Layout (atOffset)

variable {l : Layout} {i : Input} {code : Address → Prop} {st : Region} {d : DrawSite}

/-- All five invocations have the same seed and cursor and a separate
    destination. The random function's own stack lies below its entry SP. -/
structure DrawAreas (l : Layout) (d : DrawSite) (st : Region) : Prop where
  stack : Within st l.stack
  output : Within (d.region l) l.scratch
  key : Within l.seed l.stateArea
  counter : Within l.cursor l.stateArea
  stackCounter : st.Disjoint l.cursor
  stackOutput : st.Disjoint (d.region l)
  counterOutput : l.cursor.Disjoint (d.region l)
  stackKey : st.Disjoint l.seed
  counterKey : l.cursor.Disjoint l.seed
  outputKey : (d.region l).Disjoint l.seed

theorem draw_areas (v : l.Valid i) (d : DrawSite) (stack : Within st l.stack) :
    DrawAreas l d st := by
  have output := draw_area v d
  have key := (Layout.seed_regions v).1
  have counter := Layout.cursor_inside v
  exact ⟨stack,output,key,counter,
    counter.right (stack.left v.stackState),output.right (stack.left v.stackScratch),
    output.right (counter.left v.stateScratch),key.right (stack.left v.stackState),
    disjoint_flip (Layout.seed_regions v).2.1,disjoint_flip (output.right (key.left v.stateScratch))⟩

def drawWrite (l : Layout) (d : DrawSite) (st : Region) (q : Address) : Prop :=
  st.Contains q ∨ l.cursor.Contains q ∨ (d.region l).Contains q

theorem DrawAreas.owned (area : DrawAreas l d st) (q : Address)
    (h : drawWrite l d st q) : privateArea l q := by
  rcases h with stack|cursor|out
  · exact .inl (area.stack.2 q stack)
  · exact .inr (.inl (area.counter.2 q cursor))
  · exact .inr (.inr (.inl (area.output.2 q out)))

theorem DrawAreas.separate (area : DrawAreas l d st) (q : Address)
    (h : drawWrite l d st q) : ¬l.seed.Contains q := by
  intro key
  rcases h with stack|cursor|out
  · exact area.stackKey q ⟨stack,key⟩
  · exact area.counterKey q ⟨cursor,key⟩
  · exact area.outputKey q ⟨out,key⟩

theorem draw_loan (area : DrawAreas l d st) (sep : CodeSeparate l code) {inner : BorrowScope}
    (writes : ∀ q, inner.exclusive q → drawWrite l d st q)
    (reads : ∀ q, inner.shared q → code q ∨ l.seed.Contains q ∨
      (l.stack.Contains q ∧ ¬drawWrite l d st q)) :
    PacketEncode.Delegation (scope l code) inner ∧ ∀ q, inner.exclusive q → ¬inner.shared q := by
  have write := fun q h => area.owned q (writes q h)
  refine ⟨⟨?_,write⟩,?_⟩
  · rintro q (read|w)
    · rcases reads q read with txt|key|stack
      · exact .inl txt
      · exact .inr (.inr (.inl (area.key.2 q key)))
      · exact .inr (.inl stack.1)
    · exact .inr (write q w)
  · intro q w r
    rcases reads q r with txt|key|stack
    · exact sep q txt (write q w)
    · exact area.separate q (writes q w) key
    · exact stack.2 (writes q w)

theorem child_lower (v : l.Valid i) {n : Nat} (fits : n ≤ l.frame.depth) : n ≤ l.childSP.toNat :=
  fits.trans (Layout.frame_valid v).lower

theorem child_alignment (v : l.Valid i) : l.childSP.toNat % 16 = l.linkBytes :=
  (Layout.frame_valid v).aligned

end Discv5.SendMessage
