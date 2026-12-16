import ImportedProofs.Discv5SendMessage.Protected

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)

inductive Every {α : Type} (ok : α → Prop) : List α → Prop where
  | nil : Every ok []
  | cons {a xs} (head : ok a) (tail : Every ok xs) : Every ok (a :: xs)

variable {α : Type} {ok : α → Prop} {xs ys : List α}

theorem Every.append (a : Every ok xs) (b : Every ok ys) : Every ok (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head ih

theorem Every.member (a : Every ok xs) {x} (h : x ∈ xs) : ok x := by
  induction a with
  | nil => cases h
  | cons head _ ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact head
    · exact ih tail

/-- A complete access (all bytes, including any padding) lies within one
    of the three wrapper data areas. Only the children touch actions. -/
def Operand (l : Layout) : Option (Address × Nat) → Prop
  | none => True
  | some (a,w) => Within ⟨a,w⟩ l.stack ∨ Within ⟨a,w⟩ l.scratch ∨ Within ⟨a,w⟩ l.stateArea

variable {l : Layout} {i : Input} {j : Nat}

theorem Operand.owned {access : Option (Address × Nat)} (h : Operand l access)
    {a : Address} {n : Nat} (eq : access = some (a,n)) (d : Nat) (bound : d < n) :
    privateArea l (a + BitVec.ofNat 64 d) := by
  subst access
  rcases h with st|sc|ctx
  · exact .inl (st.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ st.1 d bound))
  · exact .inr (.inr (.inl (sc.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ sc.1 d bound))))
  · exact .inr (.inl (ctx.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ ctx.1 d bound)))

theorem scratch_operand (v : l.Valid i) (off : Nat) (size : off + 8 ≤ 65536) :
    Operand l (some (l.scratch.base + BitVec.ofNat 64 off,8)) :=
  .inr (.inl (offset_within v.scratch.1 (size.trans v.room) (by decide)))

theorem scratch_field (v : l.Valid i) (off d : Nat) (size : off+d+8 ≤ 65536) :
    Operand l (some (l.scratch.base + BitVec.ofNat 64 off + BitVec.ofNat 64 d,8)) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact scratch_operand v _ size

theorem sequence_operand (v : l.Valid i) (fit : j < 256) :
    Operand l (some ((l.slot j).base+104,8)) :=
  .inr (.inr (Layout.field_state v fit).2.2)

theorem stamp_operand (v : l.Valid i) (fit : j < 256) :
    Operand l (some ((l.slot j).base+64,8)) :=
  .inr (.inr (Layout.field_state v fit).1)

theorem stack_operand (v : l.Valid i) (n off width : Nat)
    (fit : n ≤ l.depth) (inside : off+width ≤ n+l.linkBytes) (pos : 0 < width) :
    Operand l (some (l.sp - BitVec.ofNat 64 n + BitVec.ofNat 64 off,width)) := by
  let r : Region := ⟨l.sp - BitVec.ofNat 64 n,n+l.linkBytes⟩
  have base : r.base.toNat = l.sp.toNat-n := Layout.stack_start v fit
  have low : l.stack.base.toNat = l.sp.toNat-l.depth := Layout.stack_start v (Nat.le_refl _)
  have bytes : r.bytes = n+l.linkBytes := rfl
  have depth : l.stack.bytes = l.depth+l.linkBytes := rfl
  have room := v.stackRoom
  have top := v.stackTop
  have valid : r.Valid := by unfold Region.Valid; omega
  have range := offset_within (r := r) valid inside pos
  refine .inl ⟨range.1,?_⟩
  intro a ha
  have included := range.2 a ha
  unfold Region.Contains at included ⊢
  omega

end Discv5.SendMessage
