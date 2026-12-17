import ImportedProofs.Discv5NodesSend.Source

namespace Discv5.NodesPack
open NodesSend (Request Record)

def size (xs : List Record) := (xs.flatMap Record.bytes).length

@[simp] theorem size_nil : size [] = 0 := rfl
@[simp] theorem size_cons (x : Record) (xs : List Record) :
    size (x::xs) = x.bytes.length + size xs := by simp [size]
@[simp] theorem size_append (xs ys : List Record) :
    size (xs ++ ys) = size xs + size ys := by simp [size]

/-- Longest initial segment that fits after the bytes already packed. -/
def cut (used : Nat) : List Record → List Record × List Record
  | [] => ([], [])
  | x :: xs =>
    if used + x.bytes.length ≤ 1000 then
      let p := cut (used + x.bytes.length) xs
      (x :: p.1,p.2)
    else ([],x :: xs)

def packet (r : Request) : Request := {r with records := (cut 0 r.records).1}
def rest (r : Request) : Request :=
  {r with start := (packet r).stop, records := (cut 0 r.records).2}

structure Ready (r : Request) : Prop where
  count : r.stop ≤ 16
  idSize : r.id.length ≤ 8
  canonical : ∀ x ∈ r.records, x.Canonical

theorem cut_spec (used : Nat) (xs : List Record) (fits : used ≤ 1000) :
    let p := cut used xs
    p.1 ++ p.2 = xs ∧ used + size p.1 ≤ 1000 ∧
      ∀ x ys, p.2 = x::ys → 1000 < used + size p.1 + x.bytes.length := by
  induction xs generalizing used with
  | nil => simp [cut,fits]
  | cons x xs ih =>
    rw [cut]
    split
    · rename_i h
      obtain ⟨splitAt,cap,more⟩ := ih _ h
      simp only [List.cons_append,size_cons,splitAt, Nat.add_assoc]
      exact ⟨True.intro, by omega, fun y ys eq => by have := more y ys eq; omega⟩
    · simp
      omega

variable {r : Request}

theorem split_packet (r : Request) : (packet r).records ++ (rest r).records = r.records :=
  (cut_spec 0 r.records (by decide)).1

theorem stop_eq (r : Request) : (rest r).stop = r.stop := by
  have len := congrArg List.length (split_packet r)
  rw [List.length_append] at len
  change r.start + (packet r).records.length + (rest r).records.length = r.start + r.records.length
  omega

theorem packet_valid (h : Ready r) : NodesSend.Valid (packet r) := by
  refine ⟨h.idSize,?_,?_⟩
  · intro x hx
    apply h.canonical
    rw [← split_packet r]
    exact List.mem_append_left _ hx
  · exact Nat.le_of_add_left_le (cut_spec 0 r.records (by decide)).2.1

theorem rest_ready (h : Ready r) : Ready (rest r) := by
  refine ⟨by rw [stop_eq]; exact h.count,h.idSize,?_⟩
  intro x hx
  apply h.canonical
  rw [← split_packet r]
  exact List.mem_append_right _ hx

theorem strict_progress (h : Ready r) (more : (rest r).records ≠ []) :
    (rest r).records.length < r.records.length := by
  have pos : 0 < (packet r).records.length := by
    cases e : r.records with
    | nil => exact False.elim (more (by simp [rest,e,cut]))
    | cons x xs =>
      have first := (h.canonical x (by simp [e])).2
      simp [packet,e,cut,show x.bytes.length ≤ 1000 by omega]
  have := congrArg List.length (split_packet r)
  rw [List.length_append] at this
  omega

/-- The first packet is emitted unconditionally, including the empty case.
    The remaining fuel counts possible returns to the outer loop. -/
def groups : Nat → Request → List Request
  | 0, r => [packet r]
  | k+1, r => packet r :: (if (rest r).records.isEmpty then [] else groups k (rest r))

def reference (r : Request) := groups r.records.length r

theorem empty_packet (e : r.records = []) : reference r = [r] := by
  cases r with
  | mk id source start total xs =>
    change xs = [] at e
    subst xs
    rfl

end Discv5.NodesPack
