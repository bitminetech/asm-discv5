import Requirements.Discv5BucketARM64
import Proofs.Discv5BucketARM64Epilogue

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

theorem Replay.firstReturn {base stop : Address} {s t : State} {trace : List Access}
    (run : Replay base stop s trace t) : StepsUntil (program base) (fun st => st.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next running inside fetched _ ih => exact .step inside (.exec running fetched) ih

theorem Replay.unique {base stop : Address} {s a b : State} {xs ys : List Access}
    (first : Replay base stop s xs a) (second : Replay base stop s ys b)
    (ar : a.pc = stop) (br : b.pc = stop) : a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ inside _ _ => exact False.elim (inside ar)
  | next _ inside fetched _ ih =>
    cases second with
    | done => exact False.elim (inside br)
    | next _ _ alternate rest =>
      cases Option.some.inj (fetched.symm.trans alternate)
      obtain ⟨rfl, rfl⟩ := ih rest ar br
      exact ⟨rfl, rfl⟩

private theorem noHooks (base address : Address) : (program base).externAt? address = none := rfl

private theorem step_deterministic (base : Address) {s a b : State}
    (first : Step (program base) s a) (second : Step (program base) s b) : a = b := by
  cases first <;> cases second <;> simp_all [noHooks]

theorem first_return_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b)
    (ar : a.pc = stop) (br : b.pc = stop) : a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      cases step_deterministic base first second
      exact ih rest ar br

def headTrace (s : State) : List Access :=
  setupTrace s ++ [⟨s.pc + 28, none, none⟩, ⟨s.pc + 32, none, none⟩]

def tailTrace (s : State) : List Access :=
  [⟨s.pc + 36, none, none⟩, ⟨s.pc + 40, none, none⟩] ++ restorationTrace s ++ returnTrace s

def callTrace (s : State) (log : List Discv5.LogDistance.ARM64.Access) : List Access :=
  headTrace s ++ log.map logAccess ++ tailTrace s

theorem callTrace_length (s : State) (log : List Discv5.LogDistance.ARM64.Access) :
    (callTrace s log).length = 18 + log.length := by
  simp only [callTrace, List.length_append, List.length_map, show (headTrace s).length = 9 by rfl,
    show (tailTrace s).length = 9 by rfl]
  omega


open Discv5.Copy.ARM64 (readBytes writeBytes_allPerm readBytes_outside)

theorem read64_same {before after : Memory} {address : Address}
    (agree : ∀ j < 8, before.cells (address + BitVec.ofNat 64 j) = after.cells (address + BitVec.ofNat 64 j)) :
    before.read64 address = after.read64 address := by
  simp only [Memory.read64, Memory.read8]
  first
  | rw [agree 0 (by decide), agree 1 (by decide), agree 2 (by decide), agree 3 (by decide),
      agree 4 (by decide), agree 5 (by decide), agree 6 (by decide), agree 7 (by decide)]
  | simp only [BitVec.add_zero] at *
    rw [agree 0 (by decide), agree 1 (by decide), agree 2 (by decide), agree 3 (by decide),
      agree 4 (by decide), agree 5 (by decide), agree 6 (by decide), agree 7 (by decide)]

theorem spill_cells {s : State} (entry : Entry s) {addr : Address}
    (outside : ¬ (stack s).Contains addr) : (entered s).mem.cells addr = s.mem.cells addr :=
  stack_prefix_outside entry (bytes := savedBytes s 6) (by rw [saved_length]; decide) outside

theorem idWord_spill {s : State} (entry : Entry s) {region : Region}
    (loan : region = localId s ∨ region = candidateId s) (i : Nat) (hi : i < 4) :
    Discv5.LogDistance.ARM64.idWord (entered s).mem region.base i =
      Discv5.LogDistance.ARM64.idWord s.mem region.base i := by
  unfold Discv5.LogDistance.ARM64.idWord
  apply congrArg rev64
  apply read64_same
  intro j hj
  apply spill_cells entry
  intro stackHit
  obtain ⟨_, _, localSeparate, candidateSeparate⟩ := entry.stackSeparate _ stackHit
  have fits : region.Valid := by rcases loan with rfl | rfl; exact entry.localIdValid; exact entry.candidateIdValid
  have offset : 8 * i + j < region.size := by
    have size : region.size = 32 := by rcases loan with rfl | rfl <;> rfl
    rw [size]
    omega
  have inLoan := offset_in fits offset
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inLoan
  rcases loan with rfl | rfl
  · exact localSeparate inLoan
  · exact candidateSeparate inLoan

theorem entered_ids {s : State} (entry : Entry s) :
    Discv5.LogDistance.ARM64.readNodeId (entered s).mem
      (Discv5.LogDistance.ARM64.leftBuffer (entered s)).base = recordedLocalId s ∧
    Discv5.LogDistance.ARM64.readNodeId (entered s).mem
      (Discv5.LogDistance.ARM64.rightBuffer (entered s)).base = recordedCandidateId s := by
  change Discv5.LogDistance.ARM64.readNodeId (entered s).mem (localId s).base =
      Discv5.LogDistance.ARM64.readNodeId s.mem (localId s).base ∧
    Discv5.LogDistance.ARM64.readNodeId (entered s).mem (candidateId s).base =
      Discv5.LogDistance.ARM64.readNodeId s.mem (candidateId s).base
  constructor <;> unfold Discv5.LogDistance.ARM64.readNodeId
  · rw [idWord_spill entry (.inl rfl) 0 (by decide), idWord_spill entry (.inl rfl) 1 (by decide),
      idWord_spill entry (.inl rfl) 2 (by decide), idWord_spill entry (.inl rfl) 3 (by decide)]
  · rw [idWord_spill entry (.inr rfl) 0 (by decide), idWord_spill entry (.inr rfl) 1 (by decide),
      idWord_spill entry (.inr rfl) 2 (by decide), idWord_spill entry (.inr rfl) 3 (by decide)]

end Discv5.Bucket.ARM64
