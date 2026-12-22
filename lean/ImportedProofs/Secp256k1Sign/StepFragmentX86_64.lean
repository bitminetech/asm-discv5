import ImportedProofs.Secp256k1Sign.StepFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


open Crypto.Poly1305.X86_64 (LocalForm operationChecked operation_checked execute_live_before)

def located : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | n, i :: tail => (n,i) :: located (n + i.len) tail

def straight : List Instr → Bool
  | [] => true
  | i :: tail =>
    operationChecked i.op && (tail.isEmpty || Crypto.X86_64.linear i) && straight tail

def Steps (l : LinkLayout) (base : Word) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ j : Nat, s.rip = base + BitVec.ofNat 64 j ∧ decodeAt l j = some i) ∧
    LocalForm i ∧ s.ms = none ∧ Steps l base tail (step i s)

def Fragment (l : LinkLayout) (base : Word) (s : Cpu) (xs : List Instr) : Prop :=
  (execute xs s).ms = none → Steps l base xs s

variable {l : LinkLayout} {base : Word} {s : Cpu} {xs ys : List Instr}

theorem Fragment.empty : Fragment l base s [] := fun _ => trivial

theorem Fragment.append (a : Fragment l base s xs)
    (b : Fragment l base (execute xs s) ys) : Fragment l base s (xs ++ ys) := by
  intro live
  rw [execute_append] at live
  have first := a (execute_live_before _ _ live)
  have second := b live
  clear a b live
  induction xs generalizing s with
  | nil => exact second
  | cons i tail ih =>
    rw [List.cons_append,Steps]
    rw [Steps] at first
    exact ⟨first.1,first.2.1,first.2.2.1,ih first.2.2.2 second⟩

def Matches (l : LinkLayout) (ps : List (Nat × Instr)) :=
  ∀ p ∈ ps, decodeAt l p.1 = some p.2

theorem Fragment.atOffset (n : Nat) (ops : List Instr)
    (eq : Matches l (located n ops)) (ok : straight ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 n) : Fragment l base s ops := by
  induction ops generalizing n s with
  | nil => exact .empty
  | cons i tail ih =>
    intro live
    rw [straight,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [located] at eq
    have shape : LocalForm i := operation_checked ok.1.1
    have before := execute_live_before _ _ live
    rw [Steps]
    refine ⟨⟨n,pc,eq (n,i) (by simp)⟩,shape,before,?_⟩
    cases tail with
    | nil => trivial
    | cons j tail =>
      have after := execute_live_before (j :: tail) (step i s) live
      have next := shape.next_pc before after (by simpa using ok.1.2)
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add] at next
      exact ih (n + i.len) (fun p h => eq p (List.mem_cons_of_mem _ h)) ok.2 next live

theorem Matches.slice {ps : List (Nat × Instr)} (h : Matches l ps) (i n : Nat)
    (ops : List Instr) (eq : (ps.drop i).take ops.length = located n ops) :
    Matches l (located n ops) := by
  intro p mem
  rw [← eq] at mem
  exact h p (List.mem_of_mem_drop (List.mem_of_mem_take mem))

theorem Fragment.extend (a : Fragment l base s xs) (n : Nat) (ys : List Instr)
    (eq : Matches l (located n ys)) (ok : straight ys = true)
    (pc : (execute xs s).rip = base + BitVec.ofNat 64 n) : Fragment l base s (xs ++ ys) :=
  a.append (.atOffset n ys eq ok pc)

end Discv5.Step.X86_64
