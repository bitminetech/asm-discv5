import ImportedProofs.Discv5NodesPack.Slice

namespace Discv5.NodesPack
open NodesSend (Request Record)
open SendMessage (Word Input)

/-- Each instruction segment is between consecutive callee or loop boundaries.
    A read includes the linked ResultRecord call and the subsequent size test. -/
inductive Local where
  | enter | beginGroup | atEnd | count | repeat | finish
  deriving DecidableEq

inductive Op where
  | localOps (part : Local)
  | read (index : Nat) (rec : Record) (accept : Bool)
  | emit (number : Nat) (g : Request)

inductive Phase where
  | entry
  | head (n : Nat) (r : Request) (i : Input)
  | scan (n : Nat) (r : Request) (i : Input) (k : Nat)
  | count (n : Nat) (r : Request) (i : Input)
  | send (n : Nat) (r : Request) (i : Input)
  | repeat (n : Nat) (r : Request) (i : Input)
  | leave (n : Nat) (r : Request) (i : Input)
  | done (n : Nat)

def used (r : Request) (k : Nat) := size (r.records.take k)
def width (r : Request) := (packet r).records.length
def more (r : Request) := !(rest r).records.isEmpty

def feed (i : Input) (r : Request) (n : Nat) := (batch i (reference r))[n]?.getD i

section
variable {r : Request} {i : Input} {n k : Nat} {flag : Word}

theorem limit_count (r : Request) : width r + (rest r).records.length = r.records.length := by
  have h := congrArg List.length (split_packet r)
  rw [List.length_append] at h
  exact h

theorem stop_packet (r : Request) : (packet r).stop = r.start + width r := rfl

theorem final_size (r : Request) : used r (width r) = (packet r).body.length := by
  unfold used
  rw [← split_packet r]
  change size (((packet r).records ++ _).take (packet r).records.length) = _
  rw [List.take_left]
  rfl

theorem accept_record (h : Ready r) (ok : k < width r) :
    ∃ fit : k < r.records.length, r.records[k] = (packet r).records[k]'ok ∧
      used r k + r.records[k].bytes.length = used r (k+1) ∧ used r (k+1) ≤ 1000 := by
  have len := limit_count r
  have fit : k < r.records.length := by omega
  have eq : r.records[k] = (packet r).records[k]'ok := by
    have aux (xs : List Record) (hk : k < xs.length) (splitAt : (packet r).records ++ (rest r).records = xs) :
        xs[k] = (packet r).records[k]'ok := by
      subst xs
      rw [List.getElem_append_left ok]
    exact aux _ _ (split_packet r)
  refine ⟨fit,eq,?_,?_⟩
  · rw [used,used,List.take_add_one,List.getElem?_eq_getElem fit,size_append]
    simp
  · have cap := (packet_valid h).capacity
    rw [← final_size] at cap
    have cutAt := List.take_append_drop (k+1) (r.records.take (width r))
    have count := congrArg size cutAt
    rw [size_append,List.take_take,Nat.min_eq_left ok] at count
    exact (Nat.le_add_right _ _).trans (count.le.trans cap)

theorem reject_record {rec : Record} {xs : List Record} (e : (rest r).records = rec :: xs) :
    ∃ fit : width r < r.records.length, r.records[width r] = rec ∧
      1000 < used r (width r) + rec.bytes.length := by
  have len := limit_count r
  rw [e,List.length_cons] at len
  have fit : width r < r.records.length := by omega
  refine ⟨fit,?_,by rw [final_size]; exact maximal r rec xs e⟩
  have aux (ys : List Record) (hk : width r < ys.length) (eq : (packet r).records ++ rec::xs = ys) :
      ys[width r] = rec := by
    subst ys
    simp [width,List.getElem_append_right]
  exact aux _ _ (by rw [← e]; exact split_packet r)

end

/-- Ghost state for grouping the actual execution. The step relation on
    machines does not assume these register, memory or call facts. -/
inductive Edge (flag : Word) (initial : Request) (input : Input) : Phase → Op → Phase → Prop where
  | enter : Edge flag initial input .entry (.localOps .enter) (.head 0 initial input)
  | beginGroup {r : Request} {i : Input} {n : Nat} : Edge flag initial input (.head n r i) (.localOps .beginGroup) (.scan n r i 0)
  | accept {r : Request} {i : Input} {n : Nat} {k : Nat} (ok : k < width r) : Edge flag initial input (.scan n r i k)
      (.read (r.start+k) ((packet r).records.get ⟨k,ok⟩) true) (.scan n r i (k+1))
  | reject {r : Request} {i : Input} {n : Nat} {rec : Record} {xs : List Record} (e : (rest r).records = rec :: xs) : Edge flag initial input (.scan n r i (width r))
      (.read (packet r).stop rec false) (.count n r i)
  | atEnd {r : Request} {i : Input} {n : Nat} (e : (rest r).records = []) : Edge flag initial input (.scan n r i (width r))
      (.localOps .atEnd) (.count n r i)
  | skip {r : Request} {i : Input} {n : Nat} (z : flag = 0) : Edge flag initial input (.count n r i) (.localOps .count) (.repeat n r i)
  | count {r : Request} {i : Input} {n : Nat} (nz : flag ≠ 0) : Edge flag initial input (.count n r i) (.localOps .count) (.send n r i)
  | emit {r : Request} {i : Input} {n : Nat} (eq : feed input initial n = prepare i (packet r)) :
      Edge flag initial input (.send n r i) (.emit n (packet r)) (.repeat n r (after (prepare i (packet r))))
  | again {r : Request} {i : Input} {n : Nat} (e : (rest r).records ≠ []) : Edge flag initial input (.repeat n r i)
      (.localOps .repeat) (.head (n+1) (rest r) i)
  | leave {r : Request} {i : Input} {n : Nat} (e : (rest r).records = []) : Edge flag initial input (.repeat n r i)
      (.localOps .repeat) (.leave (n+1) r i)
  | finish {r : Request} {i : Input} {n : Nat} : Edge flag initial input (.leave n r i) (.localOps .finish) (.done n)

end Discv5.NodesPack
