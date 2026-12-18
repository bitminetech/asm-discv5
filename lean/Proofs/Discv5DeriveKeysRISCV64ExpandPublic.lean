import Proofs.Discv5DeriveKeysRISCV64ExpandPair

import Proofs.HMACSHA256.RISCV64Determinism

namespace Discv5.DeriveKeys.RISCV64.ExpandTrace

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64 (extract)
open Crypto.RISCV64 (Addr Instruction Access checkedStep decodeBytes codeEnd)

set_option maxRecDepth 8192 in
private theorem hmac_fetch_inside {r : Routine} {base pc : Addr} {read} {op : Op}
    (actual : r.fetch (decodeAt r) Op.width (routineAddress base r) pc read = some op) :
    (pc - routineAddress base r).toNat < r.image.size := by
  by_contra outside
  unfold Routine.fetch at actual
  simp only [guard, if_neg outside, Bind.bind, Option.bind] at actual
  contradiction

private theorem rejected_guard {p : Prop} [Decidable p] {α : Type} (no : ¬ p)
    (next : Unit → Option α) : ((guard p : Option Unit) >>= next) = none := by
  simp [guard, no, Bind.bind, Option.bind]

private theorem sha_decode_inside (read : Nat → BitVec 8) (off : Nat) (i : Instruction)
    (decoded : decodeBytes read off = some i) : off < codeEnd := by
  by_contra outside
  have impossible : ¬ (off % 2 = 0 ∧ off + 2 ≤ codeEnd) := by omega
  have none : decodeBytes read off = Option.none := rejected_guard impossible _
  rw [none] at decoded
  contradiction

private theorem sha_fetch_inside {start : Addr} {s after : CPU} {trace ret}
    (actual : checkedStep start s = some (after, trace, ret)) :
    (s.pc - start).toNat < codeEnd := by
  unfold checkedStep at actual
  split at actual
  · contradiction
  · rename_i i decoded
    exact sha_decode_inside _ _ i decoded

private theorem no_resume {z w : CPU} {event : (List Crypto.RISCV64.Access)}
    (atLink : z.pc = s.pc + 264#64)
    (step : ProgramStep (hmacBase layout s) z event w) : False := by
  have delta (offset : Int) :
      z.pc - (hmacBase layout s + BitVec.ofInt 64 offset) =
        264#64 - (BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset +
          BitVec.ofInt 64 offset) := by
    rw [atLink, hmacBase, BitVec.add_assoc]
    bv_omega
  cases step with
  | hmac kind fetch _ =>
    have inside := hmac_fetch_inside fetch
    rw [routineAddress, delta] at inside
    simp only [localBodies, List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with rfl | rfl | rfl | rfl | rfl <;> cases layout <;>
      exact (by decide +kernel : ¬ _) inside
  | sha fetch =>
    have inside := sha_fetch_inside fetch
    rw [shaAddress, delta] at inside
    cases layout <;> exact (by decide +kernel : ¬ _) inside

theorem unique {y z : CPU} {xs ys : List (List Crypto.RISCV64.Access)}
    (first : ProgramExecution (hmacBase layout s) u xs y)
    (second : ProgramExecution (hmacBase layout s) u ys z)
    (endA : y.pc = s.pc + 264#64) (endB : z.pc = s.pc + 264#64) : xs = ys := by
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
      exact congrArg (List.cons _) (ih rest endA endB)

end Discv5.DeriveKeys.RISCV64.ExpandTrace

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

variable {t : CPU}

theorem Success.expand_public {l : Resources layout s} {k : Resources layout t}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    one.expandEvents = two.expandEvents := by
  obtain ⟨_, _, _, left, right⟩ := one.expand_pair two p
  have i := one.expandReady.dispatch l.geometry layout
  have j := two.expandReady.dispatch k.geometry layout
  exact (ExpandTrace.unique one.expandRun.run left.run
    (one.expandRun.result.pc.trans i.link) (left.result.pc.trans i.link)).trans
    (ExpandTrace.unique two.expandRun.run right.run
      (two.expandRun.result.pc.trans j.link) (right.result.pc.trans j.link)).symm

end Discv5.DeriveKeys.RISCV64
