import Proofs.Discv5ShellReceiveRISCV64LinuxPublicBase

namespace Discv5.ShellReceive.RISCV64.Linux

open Discv5.Baseline

noncomputable section

def hiddenKey (hidden : Address → Prop) (key : Nat) : Bool :=
  open Classical in decide (2^64 ≤ key ∨ hidden (BitVec.ofNat 64 key))

def overlay (hidden : Address → Prop) (m fixed : RAM) : RAM :=
  m.filter (fun key _ => !hiddenKey hidden key) ∪ fixed.filter (fun key _ => hiddenKey hidden key)

theorem overlayLookup (hidden : Address → Prop) (m fixed : RAM) (key : Nat) :
    (overlay hidden m fixed)[key]? = if hiddenKey hidden key then fixed[key]? else m[key]? := by
  simp only [overlay, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter']
  cases hiddenKey hidden key <;> simp <;> cases m[key]? <;> cases fixed[key]? <;> rfl

theorem keyVisible {hidden : Address → Prop} {a : Address} (visible : ¬hidden a) :
    hiddenKey hidden a.toNat = false := by
  have fits : a.toNat < 2^64 := a.isLt
  simp only [hiddenKey, decide_eq_false_iff_not, BitVec.ofNat_toNat]
  exact fun h => h.elim (Nat.not_le.mpr fits) visible

theorem overlayVisible {hidden : Address → Prop} (m fixed : RAM) {a : Address} (visible : ¬hidden a) :
    (overlay hidden m fixed)[a.toNat]? = m[a.toNat]? := by
  rw [overlayLookup, keyVisible visible]
  rfl

theorem overlayExact {hidden : Address → Prop} {m fixed : RAM} (same : SameRAM hidden m fixed) :
    overlay hidden m fixed = fixed := by
  apply Std.ExtHashMap.ext_getElem?
  intro key
  rw [overlayLookup]
  cases which : hiddenKey hidden key with
  | true => rfl
  | false =>
    have exposed := (decide_eq_false_iff_not.mp which)
    have fits : key < 2^64 := Nat.lt_of_not_ge (fun big => exposed (.inl big))
    let addr := BitVec.ofNat 64 key
    have compact : addr.toNat = key := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    have looked := same addr (fun hid => exposed (.inr hid))
    rw [compact] at looked
    exact looked

theorem overlayInsert {hidden : Address → Prop} (m fixed : RAM) {a : Address}
    (visible : ¬hidden a) (b : BitVec 8) :
    overlay hidden (m.insert a.toNat b) fixed = (overlay hidden m fixed).insert a.toNat b := by
  apply Std.ExtHashMap.ext_getElem?
  intro key
  rw [overlayLookup]
  by_cases isHere : key = a.toNat
  · subst key
    simp only [keyVisible visible, Bool.false_eq_true, if_false, Std.ExtHashMap.getElem?_insert,
      BEq.rfl, if_true]
  · have away : (a.toNat == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm isHere)
    simp only [Std.ExtHashMap.getElem?_insert, away, Bool.false_eq_true, if_false, overlayLookup]

theorem overlayFold {hidden : Address → Prop} {α : Type} (rows : List α)
    (physical : α → Address) (byte : α → BitVec 8) (m fixed : RAM)
    (visible : ∀ r ∈ rows, ¬hidden (physical r)) :
    rows.foldl (fun mem r => mem.insert (physical r).toNat (byte r)) (overlay hidden m fixed) =
      overlay hidden (rows.foldl (fun mem r => mem.insert (physical r).toNat (byte r)) m) fixed := by
  induction rows generalizing m with
  | nil => rfl
  | cons row tail ih =>
    simp only [List.foldl_cons]
    rw [← overlayInsert m fixed (visible row (List.mem_cons_self ..))]
    exact ih _ (fun r inside => visible r (List.mem_cons_of_mem _ inside))

end
end Discv5.ShellReceive.RISCV64.Linux
