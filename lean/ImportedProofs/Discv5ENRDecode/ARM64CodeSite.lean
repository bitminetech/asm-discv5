import ImportedProofs.Discv5ENRDecode.ARM64PlatformImage

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def safeWord (w : BitVec 32) : Bool := (decode w).any scalarOpcode

/-- Little-endian words, rejecting both unclassified opcodes and partial words. -/
def scalarCode : List (BitVec 8) → Bool
  | [] => true
  | a :: b :: c :: d :: rest => safeWord (d ++ c ++ b ++ a) && scalarCode rest
  | _ => false

theorem scalarCode_words (ws : List (BitVec 32)) :
    scalarCode (ws.flatMap Program.wordToBytesLE) = ws.all safeWord := by
  induction ws with
  | nil => rfl
  | cons w tail ih =>
    rw [List.flatMap_cons, List.all_cons]
    simp only [Program.wordToBytesLE, List.cons_append, List.nil_append, scalarCode, ih]
    bv_normalize

theorem scalarCode_chunk {bytes : List (BitVec 8)} (checked : scalarCode bytes = true)
    (i : Nat) (inside : 4 * i < bytes.length) :
    ∃ a b c d rest, bytes.drop (4 * i) = a :: b :: c :: d :: rest ∧ safeWord (d ++ c ++ b ++ a) = true := by
  induction i generalizing bytes with
  | zero =>
    match bytes with
    | [] => simp at inside
    | [_] | [_, _] | [_, _, _] => contradiction
    | a :: b :: c :: d :: rest => exact ⟨a, b, c, d, rest, rfl, (Bool.and_eq_true_iff.mp checked).1⟩
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop]
    apply ih
    · match bytes with
      | [] => rfl
      | [_] | [_, _] | [_, _, _] => contradiction
      | _ :: _ :: _ :: _ :: _ => exact (Bool.and_eq_true_iff.mp checked).2
    · simp only [List.length_drop]; omega

/-- The entry address is a word boundary in this program. -/
def CodeSite (prog : Program) (pc : BitVec 64) : Prop :=
  ∃ i : Nat, 4 * i < prog.code.length ∧ pc = prog.base + BitVec.ofNat 64 (4 * i)

theorem CodeSite.safe {prog : Program} {pc : BitVec 64} {m : Memory}
    (site : CodeSite prog pc) (loaded : prog.CodeLoaded m) (checked : scalarCode prog.code = true) :
    safeWord (m.read32 pc) = true := by
  obtain ⟨i, inside, rfl⟩ := site
  obtain ⟨a, b, c, d, rest, eq, safe⟩ := scalarCode_chunk checked i inside
  have len := congrArg List.length eq
  simp only [List.length_drop, List.length_cons] at len
  have get (j : Nat) (hj : j < 4) :
      m.read8 (prog.base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      (a :: b :: c :: d :: rest)[j]'(by simp; omega) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (codeLoaded_iff.mp loaded).2.2 _ (by omega) |>.1]
    have found := congrArg (fun l : List (BitVec 8) => l[j]?) eq
    simp only [List.getElem?_drop, List.getElem?_eq_getElem (show 4 * i + j < prog.code.length by omega),
      List.getElem?_eq_getElem (show j < (a :: b :: c :: d :: rest).length by simp; omega),
      Option.some.injEq] at found
    exact found
  have first := get 0 (by decide)
  rw [BitVec.add_zero] at first
  rw [Memory.read32, BitVec.add_zero, first, get 1 (by decide), get 2 (by decide), get 3 (by decide)]
  exact safe

theorem platformOfWords {prog : Program} {m : Memory}
    (safe : ∀ pc : BitVec 64, pc.toNat % 4 = 0 → m.canExec pc 4 = true → safeWord (m.read32 pc) = true) :
    PlatformImage prog m := by
  intro pc op fetch
  have x := fetchMem_some_canExec prog m pc op fetch
  unfold Program.fetchMem at fetch
  split at fetch
  · contradiction
  split at fetch
  · contradiction
  next aligned =>
    simp only [x, Bool.not_true, Bool.false_eq_true, if_false] at fetch
    have ok := safe pc (not_not.mp aligned) x
    rwa [safeWord, fetch, Option.any_some] at ok

end Discv5.ENRDecode.ARM64
