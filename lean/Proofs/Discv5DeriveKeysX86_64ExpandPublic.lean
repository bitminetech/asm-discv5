import Proofs.Discv5DeriveKeysX86_64ExpandPair

namespace Discv5.DeriveKeys.X86_64.ExpandTrace

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract)
open Crypto.X86_64 (ObservedExecution Event codeEnd)

/-- Relative offsets remain well defined if a linked image is rebased near
the end of the address space. The individual instruction starts are disjoint
in the common base-relative coordinates. -/
private theorem linked_interval (base pc offset : Val) (size : Nat)
    (valid : offset.toNat + size ≤ 2 ^ 64)
    (inside : (pc - (base + offset)).toNat < size) :
    offset.toNat ≤ (pc - base).toNat ∧ (pc - base).toNat < offset.toNat + size := by
  have relative : pc - base = (pc - (base + offset)) + offset := by
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [relative, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 8192 in
private theorem hmac_fetch_inside {r : Routine} {base pc : Val} {read} {op : Instr}
    (actual : r.fetch (Crypto.HMACSHA256.X86_64.decodeAt r) Instr.len (routineAddress base r) pc read = some op) :
    (pc - routineAddress base r).toNat < r.image.size := by
  by_contra outside
  unfold Routine.fetch at actual
  simp only [guard, if_neg outside, Bind.bind, Option.bind] at actual
  contradiction

private theorem sha_fetch_inside {start : Val} {s : Cpu} {i : Instr}
    (actual : Crypto.X86_64.fetch start s = some i) :
    (s.rip - start).toNat < codeEnd := by
  by_contra outside
  unfold Crypto.X86_64.fetch at actual
  simp only [guard, if_neg outside, Bind.bind, Option.bind] at actual
  contradiction

private def routineStart (r : Routine) : Nat := (BitVec.ofInt 64 r.offset).toNat

private def routineEnd (r : Routine) : Nat := routineStart r + r.image.size

private theorem local_range_bound {r : Routine} (kind : r ∈ localBodies) : routineEnd r ≤ 4096 := by
  simp only [localBodies, List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem hmac_interval {r : Routine} {base pc : Val} {read} {op : Instr}
    (kind : r ∈ localBodies)
    (actual : r.fetch (Crypto.HMACSHA256.X86_64.decodeAt r) Instr.len (routineAddress base r) pc read = some op) :
    routineStart r ≤ (pc - base).toNat ∧ (pc - base).toNat < routineEnd r := by
  have valid : routineEnd r ≤ 2 ^ 64 := (local_range_bound kind).trans (by decide)
  exact linked_interval _ _ _ _ valid (hmac_fetch_inside actual)

private theorem sha_interval {base : Val} {s : Cpu} {i : Instr}
    (actual : Crypto.X86_64.fetch (shaAddress base) s = some i) :
    (BitVec.ofInt 64 sha256Offset).toNat ≤ (s.rip - base).toNat ∧
      (s.rip - base).toNat < (BitVec.ofInt 64 sha256Offset).toNat + codeEnd :=
  linked_interval _ _ _ _ (by decide +kernel) (sha_fetch_inside actual)

private def intervalsApart (a b : Routine) : Prop :=
  routineEnd a ≤ routineStart b ∨ routineEnd b ≤ routineStart a

private instance (a b : Routine) : Decidable (intervalsApart a b) :=
  inferInstanceAs (Decidable (_ ≤ _ ∨ _ ≤ _ : Prop))

set_option maxRecDepth 16384 in
private theorem local_intervals_apart : localBodies.Pairwise intervalsApart := by
  decide +kernel

private theorem pairwise_routines {rs : List Routine} {a b : Routine}
    (apart : rs.Pairwise intervalsApart) (one : a ∈ rs) (two : b ∈ rs) :
    a = b ∨ intervalsApart a b := by
  induction rs with
  | nil => simp at one
  | cons head tail ih =>
    have separated := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp one with rfl | inTail
    · rcases List.mem_cons.mp two with rfl | otherTail
      · exact .inl rfl
      · exact .inr (separated.1 b otherTail)
    · rcases List.mem_cons.mp two with rfl | otherTail
      · exact .inr ((separated.1 a inTail).symm)
      · exact ih separated.2 inTail otherTail

private theorem routines_equal {r q : Routine} {place : Nat}
    (leftKind : r ∈ localBodies) (rightKind : q ∈ localBodies)
    (left : routineStart r ≤ place ∧ place < routineEnd r)
    (right : routineStart q ≤ place ∧ place < routineEnd q) : r = q := by
  rcases pairwise_routines local_intervals_apart leftKind rightKind with same | disjoint
  · exact same
  · unfold intervalsApart at disjoint
    omega

private theorem hmac_excludes_sha {r : Routine} {base : Val} {s : Cpu} {read} {op : Instr}
    {i : Instr} (kind : r ∈ localBodies)
    (hmac : r.fetch (Crypto.HMACSHA256.X86_64.decodeAt r) Instr.len (routineAddress base r) s.rip read = some op)
    (sha : Crypto.X86_64.fetch (shaAddress base) s = some i) : False := by
  have upper := (hmac_interval kind hmac).2
  have lower := (sha_interval sha).1
  have far : 4096 ≤ (BitVec.ofInt 64 sha256Offset).toNat := by decide +kernel
  have localBound := local_range_bound kind
  omega

inductive Flat (base : Val) (a : Authority) : Cpu → Event → Cpu → Prop where
  | body {s e t} (step : ProgramStep base a s e t) : Flat base a s e t
  | sha {s i accesses t}
      (fetch : Crypto.X86_64.fetch (shaAddress base) s = some i)
      (step : Crypto.X86_64.stepLoaded (shaAddress base) s = some t)
      (data : Crypto.X86_64.dataAccesses i s = some accesses) :
      Flat base a s (s.rip, i, accesses) t

inductive Path (base : Val) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s) : Path base a s [] s
  | cons {s e t es u} (head : Flat base a s e t) (tail : Path base a t es u) :
      Path base a s (e :: es) u

theorem Flat.deterministic {e f : Event}
    (left : Flat base a s e u) (right : Flat base a s f v) : e = f ∧ u = v := by
  cases left with
  | body l =>
    cases l with
    | localStep kind fetched _ _ _ data _ =>
      cases right with
      | body k =>
        cases k with
        | localStep other observed _ _ _ access _ =>
          have eq := routines_equal kind other (hmac_interval kind fetched) (hmac_interval other observed)
          subst_vars
          cases Option.some.inj (fetched.symm.trans observed)
          cases Option.some.inj (data.symm.trans access)
          exact ⟨rfl, rfl⟩
      | sha observed _ _ => exact (hmac_excludes_sha kind fetched observed).elim
  | sha fetched stepped data =>
    cases right with
    | body k =>
      cases k with
      | localStep kind observed _ _ _ _ _ => exact (hmac_excludes_sha kind observed fetched).elim
    | sha observed next access =>
      cases Option.some.inj (fetched.symm.trans observed)
      cases Option.some.inj (stepped.symm.trans next)
      cases Option.some.inj (data.symm.trans access)
      exact ⟨rfl, rfl⟩

theorem before {xs ys : List Event} (run : ObservedExecution (shaAddress base) s xs u)
    (more : Path base a u ys v) : Path base a s (xs ++ ys) v := by
  induction run with
  | nil => exact more
  | cons fetch step data _ ih => exact .cons (.sha fetch step data) (ih more)

theorem flatten {xs : List Event} (run : LinkedExecution base a s xs u) :
    Path base a s xs u := by
  induction run with
  | nil => exact .nil _
  | localStep step _ ih => exact .cons (.body step) ih
  | shaCall call _ ih => exact before call.execution ih

private theorem no_resume {z w : Cpu} {event : Crypto.X86_64.Event}
    (atLink : z.rip = s.rip + 383#64)
    (step : Flat (hmacBase layout s) a z event w) : False := by
  have delta (offset : Int) :
      z.rip - (hmacBase layout s + BitVec.ofInt 64 offset) =
        383#64 - (BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset +
          BitVec.ofInt 64 offset) := by
    rw [atLink, hmacBase, BitVec.add_assoc]
    bv_omega
  cases step with
  | body h =>
    cases h with
    | localStep kind fetch _ _ _ _ _ =>
      have inside := hmac_fetch_inside fetch
      rw [routineAddress, delta] at inside
      simp only [localBodies, List.mem_cons, List.not_mem_nil, or_false] at kind
      rcases kind with rfl | rfl | rfl | rfl | rfl <;> cases layout <;>
        exact (by decide +kernel : ¬ _) inside
  | sha fetch _ _ =>
    have inside := sha_fetch_inside fetch
    rw [shaAddress, delta] at inside
    cases layout <;> exact (by decide +kernel : ¬ _) inside

theorem unique {y z : Cpu} {xs ys : List Crypto.X86_64.Event}
    (first : LinkedExecution (hmacBase layout s) a u xs y)
    (second : LinkedExecution (hmacBase layout s) a u ys z)
    (endA : y.rip = s.rip + 383#64) (endB : z.rip = s.rip + 383#64) : xs = ys := by
  replace first := flatten first
  replace second := flatten second
  induction first generalizing z ys with
  | nil =>
    cases second with
    | nil => rfl
    | cons head _ => exact (no_resume endA head).elim
  | cons head _ ih =>
    cases second with
    | nil => exact (no_resume endB head).elim
    | cons next rest =>
      obtain ⟨rfl, rfl⟩ := head.deterministic next
      exact congrArg (List.cons _) (ih endA endB rest)

end Discv5.DeriveKeys.X86_64.ExpandTrace

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

variable {t : Cpu} {b : Authority}

theorem Success.expand_public {l : Resources layout s a} {k : Resources layout t b}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    one.expandEvents = two.expandEvents := by
  obtain ⟨_, _, _, left, right⟩ := one.expand_pair two p
  have i := one.expandReady.dispatch l.geometry layout
  have j := two.expandReady.dispatch k.geometry layout
  exact (ExpandTrace.unique one.expandRun.run left.run
    (one.expandRun.result.pc.trans i.link) (left.result.pc.trans i.link)).trans
    (ExpandTrace.unique two.expandRun.run right.run
      (two.expandRun.result.pc.trans j.link) (right.result.pc.trans j.link)).symm

end Discv5.DeriveKeys.X86_64
