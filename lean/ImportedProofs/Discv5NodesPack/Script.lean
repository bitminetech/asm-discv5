import ImportedProofs.Discv5NodesPack.Route

namespace Discv5.NodesPack
open NodesSend (Request Record)
open SendMessage (Word Input)

inductive Path {S : Type} (step : S → Op → S → Prop) : S → List Op → S → Prop where
  | nil (s) : Path step s [] s
  | cons {s t u a as} (first : step s a t) (tail : Path step t as u) : Path step s (a::as) u

variable {S : Type} {step : S → Op → S → Prop} {s t u : S} {a b : List Op}

theorem Path.append (x : Path step s a t) (y : Path step t b u) : Path step s (a++b) u := by
  induction x with
  | nil => exact y
  | cons first _ ih => exact .cons first (ih y)

theorem Path.single {op} (h : step s op t) : Path step s [op] t := .cons h (.nil _)

def accepts (r : Request) (k : Nat) :=
  (List.range k).map fun j =>
    if h : j < width r then
      Op.read (r.start+j) ((packet r).records.get ⟨j,h⟩) true
    else Op.localOps .atEnd

def close (r : Request) :=
  match (rest r).records with
  | [] => Op.localOps .atEnd
  | rec::_ => Op.read (packet r).stop rec false

def group (flag : Word) (n : Nat) (r : Request) :=
  [.localOps .beginGroup] ++ accepts r (width r) ++ [close r,.localOps .count] ++
    (if flag = 0 then [] else [.emit n (packet r)]) ++ [.localOps .repeat]

def rounds (flag : Word) (n : Nat) (r : Request) : Nat → List Op
  | 0 => group flag n r
  | k+1 => group flag n r ++
      if (rest r).records.isEmpty then [] else rounds flag (n+1) (rest r) k

def script (flag : Word) (r : Request) : List Op :=
  .localOps .enter :: (rounds flag 0 r r.records.length ++ [.localOps .finish])

variable {flag : Word} {r R : Request} {i I : Input} {n k : Nat}

theorem accepts_path (h : k ≤ width r) : Path (Edge flag R I) (.scan n r i 0)
    (accepts r k) (.scan n r i k) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    have ok : k < width r := h
    rw [accepts,List.range_succ,List.map_append,List.map_singleton,dif_pos ok]
    exact (ih (Nat.le_of_lt ok)).append (.single (.accept ok))

theorem closed : Path (Edge flag R I) (.scan n r i (width r)) [close r] (.count n r i) := by
  unfold close
  split
  · rename_i e
    exact .single (.atEnd e)
  · rename_i e
    exact .single (.reject e)

def Connected (flag : Word) (R : Request) (I : Input) (n : Nat) (r : Request) (i : Input) :=
  flag ≠ 0 → (batch I (reference R)).drop n = batch i (reference r)

def next (flag : Word) (r : Request) (i : Input) :=
  if flag = 0 then i else after (prepare i (packet r))

theorem head_feed (h : Ready r) (link : Connected flag R I n r i) (nz : flag ≠ 0) :
    feed I R n = prepare i (packet r) := by
  have splitAt := link nz
  rw [first_group h,batch] at splitAt
  have eq := congrArg (fun xs => xs[0]?) splitAt
  simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at eq
  rw [feed,eq]
  rfl

theorem tail_feed (h : Ready r) (link : Connected flag R I n r i) (e : (rest r).records ≠ []) :
    Connected flag R I (n+1) (rest r) (next flag r i) := by
  intro nz
  have head := link nz
  have no : ¬ (rest r).records.isEmpty = true := fun a => e (List.isEmpty_iff.mp a)
  rw [first_group h,if_neg no,batch] at head
  rw [← List.drop_drop,head,next,if_neg nz]
  rfl

theorem before_repeat (h : Ready r) (link : Connected flag R I n r i) :
    Path (Edge flag R I) (.head n r i)
      ([.localOps .beginGroup] ++ accepts r (width r) ++ [close r,.localOps .count] ++
        (if flag = 0 then [] else [.emit n (packet r)]))
      (.repeat n r (next flag r i)) := by
  rw [List.append_assoc _ [close r,.localOps .count]]
  refine Path.append ((Path.single .beginGroup).append (accepts_path (Nat.le_refl _))) ?_
  have stop : Path (Edge flag R I) (.scan n r i (width r)) [close r] (.count n r i) := closed
  unfold next
  split
  · rename_i z
    exact stop.append (.single (.skip z))
  · rename_i nz
    exact stop.append (.cons (.count nz) (.single (.emit (head_feed h link nz))))

theorem rounds_path (h : Ready r) (link : Connected flag R I n r i) (fuel : r.records.length ≤ k) :
    ∃ r' i', Path (Edge flag R I) (.head n r i) (rounds flag n r k)
      (.leave (n+(reference r).length) r' i') := by
  induction k generalizing n r i with
  | zero =>
    have e : (rest r).records = [] := by
      by_contra more
      have := strict_progress h more
      omega
    rw [rounds,first_group h,e]
    exact ⟨r,_,(before_repeat h link).append (.single (.leave e))⟩
  | succ k ih =>
    rw [rounds,first_group h]
    split
    · rename_i empty
      rw [List.append_nil]
      exact ⟨r,_,(before_repeat h link).append (.single (.leave (List.isEmpty_iff.mp empty)))⟩
    · rename_i no
      have e : (rest r).records ≠ [] := by
        intro eq
        simp [eq] at no
      have p := strict_progress h e
      obtain ⟨r',i',tail⟩ := ih (rest_ready h) (tail_feed h link e) (by omega)
      rw [List.length_cons,show n+((reference (rest r)).length+1) =
        n+1+(reference (rest r)).length by omega]
      exact ⟨_,_,((before_repeat h link).append (.single (.again e))).append tail⟩

theorem program_path (h : Ready r) (i : Input) (flag : Word) :
    Path (Edge flag r i) .entry (script flag r) (.done (reference r).length) := by
  obtain ⟨_,_,path⟩ := rounds_path h (flag := flag) (n := 0) (I := i) (R := r) (i := i)
    (fun _ => rfl) (Nat.le_refl _)
  rw [Nat.zero_add] at path
  exact .cons .enter (path.append (.single .finish))

end Discv5.NodesPack
