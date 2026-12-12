import ImportedProofs.Discv5ChallengeNew.X86_64.Fetch

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

abbrev Family := Fin 7

def familyRegion (s : Cpu) (sha : Val) (f : Family) : Region :=
  (codeRegions s sha)[f.val]'(by exact f.isLt)

def familyFetch (s : Cpu) (sha : Val) (d : UInt32) (f : Family) (v : Cpu) : Option Instr :=
  match f.val with
  | 0 => fetch s.rip v
  | 1 => Copy.X86_64.fetch (copyBase s.rip) v
  | 2 => Random.X86_64.fetch (randomBase s.rip) d v
  | 3 | 4 => NodeFind.X86_64.fetch (nodeFindBase s.rip) v
  | 5 => StoreBE.X86_64.fetch (storeBase s.rip) v
  | _ => Crypto.X86_64.fetch sha v

abbrev PublicEvent := Val × Nat × List DataAccess

def publicEvent (e : Event) : PublicEvent := (e.1, e.2.1.len, e.2.2)
def copyEvent (e : Copy.X86_64.Observation) : PublicEvent := (e.fetch, e.width, copyData e)
def findEvent (e : NodeFind.X86_64.Access) : PublicEvent := (e.pc, e.length, findData e)
def storeEvent (e : StoreBE.X86_64.Observation) : PublicEvent := (e.fetch, e.width, storeData e)

def familyReport (f : Family) (v : Cpu) (i : Instr) : Option PublicEvent :=
  match f.val with
  | 0 | 2 => (Random.X86_64.accesses i v).map (fun data => (v.rip, i.len, data))
  | 1 => some (copyEvent (Copy.X86_64.observe v i))
  | 3 | 4 => some (findEvent (NodeFind.X86_64.observe v i))
  | 5 => some (storeEvent (StoreBE.X86_64.observe v i))
  | _ => (Crypto.X86_64.dataAccesses i v).map (fun data => (v.rip, i.len, data))

private theorem pairwise_index {α : Type} {R : α → α → Prop} {l : List α}
    (p : l.Pairwise R) (i j : Nat) (h : j < l.length) (lt : i < j) :
    R (l[i]'(by omega)) l[j] := by
  induction l generalizing i j with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.pairwise_cons] at p
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact p.1 _ (List.getElem_mem (l := xs) (by simpa using h))
      | succ i => exact ih p.2 i j (by simpa using h) (by omega)

theorem family_unique {s : Cpu} {sha d a} (entry : Entry s sha d a) {f g : Family} {pc : Val}
    (x : (familyRegion s sha f).Contains pc) (y : (familyRegion s sha g).Contains pc) : f = g := by
  have fBound : f.val < (codeRegions s sha).length := by exact f.isLt
  have gBound : g.val < (codeRegions s sha).length := by exact g.isLt
  rcases Nat.lt_trichotomy f.val g.val with less | eq | more
  · exact (pairwise_index entry.codeSeparate f.val g.val gBound less pc ⟨x, y⟩).elim
  · exact Fin.ext eq
  · exact (pairwise_index entry.codeSeparate g.val f.val fBound more pc ⟨y, x⟩).elim

/-- A native retirement is selected by the actual PC in the disjoint linked
images. The caller's own return address is the only external stop. -/
inductive NativePrefix (s : Cpu) (sha : Val) (d : UInt32) (env : Environment (scope s sha)) :
    Nat → Cpu → List PublicEvent → Cpu → Prop
  | nil (tick : Nat) (v : Cpu) : NativePrefix s sha d env tick v [] v
  | cons {tick : Nat} {v next out : Cpu} {f : Family} {i : Instr} {event : PublicEvent} {tail : List PublicEvent} :
      v.ms = none → v.rip ≠ continuation s →
      (familyRegion s sha f).Contains v.rip →
      familyFetch s sha d f {v with mem := env.memory tick v} = some i →
      familyReport f {v with mem := env.memory tick v} i = some event →
      X86.step i {v with mem := env.memory tick v} = next →
      NativePrefix s sha d env (tick + 1) next tail out →
      NativePrefix s sha d env tick v (event :: tail) out

theorem NativePrefix.append {s u v t : Cpu} {sha d env tick head tail}
    (a : NativePrefix s sha d env tick u head v)
    (b : NativePrefix s sha d env (tick + head.length) v tail t) :
    NativePrefix s sha d env tick u (head ++ tail) t := by
  induction a with
  | nil => exact b
  | cons live before located fetched seen step rest ih =>
    apply NativePrefix.cons live before located fetched seen step
    apply ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using b

theorem NativePrefix.extend {s u v t : Cpu} {sha d env tick head whole a}
    (entry : Entry s sha d a) (complete : NativePrefix s sha d env tick u whole t)
    (returned : t.rip = continuation s) (part : NativePrefix s sha d env tick u head v) :
    ∃ tail, whole = head ++ tail ∧ NativePrefix s sha d env (tick + head.length) v tail t := by
  induction complete generalizing v head with
  | nil =>
    cases part with
    | nil => exact ⟨[], rfl, .nil _ _⟩
    | cons _ before _ _ _ _ _ => exact (before returned).elim
  | cons live before located fetched seen step rest ih =>
    cases part with
    | nil => exact ⟨_, rfl, .cons live before located fetched seen step rest⟩
    | cons _ _ located' fetched' seen' step' rest' =>
      cases family_unique entry located located'
      cases Option.some.inj (fetched.symm.trans fetched')
      cases Option.some.inj (seen.symm.trans seen')
      cases step.symm.trans step'
      obtain ⟨tail, same, run⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) same, by
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using run⟩

theorem NativePrefix.split_at {s u t : Cpu} {sha d env tick trace}
    (path : NativePrefix s sha d env tick u trace t) (n : Nat) (cut : n ≤ trace.length) :
    ∃ mid, NativePrefix s sha d env tick u (trace.take n) mid ∧
      NativePrefix s sha d env (tick + n) mid (trace.drop n) t := by
  induction path generalizing n with
  | nil =>
    have zero : n = 0 := by simpa using cut
    subst n
    exact ⟨_, .nil _ _, .nil _ _⟩
  | cons live before loc fetch seen exec rest ih =>
    cases n with
    | zero => exact ⟨_, .nil _ _, .cons live before loc fetch seen exec rest⟩
    | succ n =>
      obtain ⟨mid, left, right⟩ := ih n (by simp only [List.length_cons] at cut; omega)
      exact ⟨mid, .cons live before loc fetch seen exec left, by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1] using right⟩

theorem NativePrefix.return_unique {s u v t : Cpu} {sha d env tick left right a}
    (entry : Entry s sha d a) (first : NativePrefix s sha d env tick u left t)
    (second : NativePrefix s sha d env tick u right v)
    (hT : t.rip = continuation s) (hV : v.rip = continuation s) : left = right ∧ t = v := by
  obtain ⟨tail, same, remaining⟩ := first.extend entry hT second
  cases remaining with
  | nil => exact ⟨by simpa only [List.append_nil] using same, rfl⟩
  | cons _ before _ _ _ _ _ => exact (before hV).elim

end Discv5.ChallengeNew.X86_64
