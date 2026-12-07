import Requirements.Discv5ShellNowARM64Linux
import Proofs.Discv5ShellEndpointARM64Words
import Proofs.Discv5NodeRemoveARM64Memory

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within Span slice)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same slice_inside)
open Discv5.Bucket.ARM64 (wordBytes write64_bytes write64_outside read64_write64)
open Discv5.Copy.ARM64 (writeBytes_perm)
open Discv5.Model.NodeRemove.ARM64 (write8_cell_other write8_canRead)
open Discv5.StoreBE.ARM64 (write8_perm)

def Frame (base : Address) (m n : Memory) : Prop :=
  (∀ a, ¬ Within base 16 a → n.cells a = m.cells a) ∧ ∀ a, n.perm a = m.perm a

private theorem partialFrame (base : Address) (m : Memory) (writes : List (Fin 16 × BitVec 8)) :
    Frame base m
      (writes.foldl (fun previous (i, value) => previous.write8 (base + BitVec.ofNat 64 i.val) value) m) := by
  induction writes generalizing m with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons head tail ih =>
    let atAddr := base + BitVec.ofNat 64 head.1.val
    let next := m.write8 atAddr head.2
    change Frame base m (tail.foldl (fun previous (i, value) =>
      previous.write8 (base + BitVec.ofNat 64 i.val) value) next)
    have frame := ih next
    refine ⟨?_, fun a => (frame.2 a).trans (write8_perm _ _ _ _)⟩
    intro a outside
    have apart : a ≠ atAddr := fun h => outside ⟨head.1.val, head.1.isLt, h⟩
    exact (frame.1 a outside).trans (write8_cell_other _ _ _ _ apart)

theorem memory_frame (c : Completion) (base : Address) (m : Memory) :
    Frame base m (c.memory m base) := by
  cases reply : c.reply with
  | error errno positive bounded =>
    simpa only [Completion.memory, reply] using partialFrame base m c.partialWrites
  | time sample =>
    simp only [Completion.memory, reply]
    constructor
    · intro a away
      have tail : ¬ Within (base + 8#64) 8 a :=
        fun hit => away (slice_inside (first := 8) (by decide) hit)
      have head : ¬ Within base 8 a := by
        rintro ⟨i, hi, eq⟩
        exact away ⟨i, by omega, eq⟩
      exact (write64_outside _ _ _ _ tail).trans (write64_outside _ _ _ _ head)
    · intro a
      rw [write64_bytes, writeBytes_perm, write64_bytes, writeBytes_perm]

private theorem writtenReadable (m : Memory) (base dest : Address) (n : Nat) (data : List (BitVec 8))
    (readable : m.canRead dest n = true) : (m.writeBytes base data).canRead dest n = true := by
  induction data generalizing m base with
  | nil => exact readable
  | cons value rest ih =>
    exact ih (m.write8 base value) (base + 1#64) (write8_canRead _ _ _ _ _ readable)

theorem sample_words (m : Memory) (base : Address) (sample : Discv5.ShellNow.Timespec) :
    let final := (m.write64 base sample.seconds).write64 (base + 8#64) sample.nanoseconds
    final.read64 base = sample.seconds ∧ final.read64 (base + 8#64) = sample.nanoseconds := by
  exact ⟨(by
    have keep := Discv5.ShellEndpoint.ARM64.read_other_word (m.write64 base sample.seconds)
      base sample.nanoseconds (i := 0) (j := 8) (by decide) (by decide) (by decide)
    simpa only [BitVec.add_zero, read64_write64] using keep),
    read64_write64 _ _ _⟩

theorem sample_readable (m : Memory) (base : Address) (sample : Discv5.ShellNow.Timespec)
    (granted : m.canRead base 16 = true) :
    ((m.write64 base sample.seconds).write64 (base + 8#64) sample.nanoseconds).canRead base 16 = true := by
  rw [write64_bytes, write64_bytes]
  exact writtenReadable _ _ _ _ _ (writtenReadable _ _ _ _ _ granted)

private theorem writable_nth {m : Memory} {base : Address} {n : Nat}
    (granted : m.canWrite base n = true) (i : Nat) (inside : i < n) :
    (m.perm (base + BitVec.ofNat 64 i)).w = true := by
  have pick := Discv5.Zero.ARM64.allPerm_split m base (fun p => p.w && !p.x) i (n - i)
  unfold Memory.canWrite at granted
  rw [show n = i + (n-i) by omega, pick] at granted
  have rest := (Bool.and_eq_true_iff.mp granted).2
  rw [show n-i = (n-i-1)+1 by omega, Memory.allPerm] at rest
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).1).1

theorem restore_frozen (c : Completion) (base : Address) (m : Memory)
    (grant : m.canWrite base 16 = true) :
    (⟨fun a => if (m.perm a).frozen then m.cells a else (c.memory m base).cells a⟩ : Memory) =
      c.memory m base := by
  apply congrArg Memory.mk
  funext a
  by_cases frozen : (m.perm a).frozen = true
  · rw [if_pos frozen]
    apply Eq.symm
    apply (memory_frame c base m).1
    rintro ⟨i, inside, rfl⟩
    have writable := writable_nth grant i inside
    cases p : m.perm (base + BitVec.ofNat 64 i) with
    | none => simp [p] at writable
    | some perm =>
      have write : perm.w = true := by simpa [p] using writable
      simp [Perm.frozen, p, write] at frozen
  · exact if_neg frozen

end Discv5.ShellNow.ARM64.Linux
