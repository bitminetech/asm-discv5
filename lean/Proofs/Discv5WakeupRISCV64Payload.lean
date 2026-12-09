import Proofs.Discv5WakeupRISCV64Restore

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def payloadTrace (base result : Address) := [event base 34] ++
  if result = 0#64 then [] else [event base 35 (result + 16#64)]

theorem publish_payload {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 34 s)
    (result deadline : Address) (haveResult : Gpr.read s .a0 = some result)
    (haveDeadline : Gpr.read s .s0 = some deadline)
    (owned : result ≠ 0#64 → ∀ i < 8, CanWrite p initial (result + 16#64 + BitVec.ofNat 64 i))
    (aligned : result ≠ 0#64 → (result + 16#64).toNat % 8 = 0) :
    ∃ t, Replay base (link initial) s (payloadTrace base result) t ∧ Cursor p initial base 36 t ∧
      (∀ reg : Gpr, reg.read t = reg.read s) ∧
      (result = 0#64 → t.mem = s.mem) ∧
      (result ≠ 0#64 → t.mem = (Discv5.Bucket.RISCV64.patchWord s (p.physical (result + 16#64)) deadline).mem) := by
  by_cases zero : result = 0#64
  · obtain ⟨branch, done⟩ := cursor.branchAt (j:=36) entry .a0 result true true 4
      ((Gpr.read_prepared _ _ _ _).trans haveResult) rfl (by simp [zero]) (by decide +kernel)
    refine ⟨jumpTo s (sitePC base 36), ?_, done, ?_, ?_, ?_⟩
    · simpa [payloadTrace, zero] using branch
    · exact fun reg => Gpr.read_jump _ _ reg
    · intro _; exact jump_mem _ _
    · intro nonzero; exact (nonzero zero).elim
  · obtain ⟨branch, at35⟩ := cursor.branchAt (j:=35) entry .a0 result true false 4
      ((Gpr.read_prepared _ _ _ _).trans haveResult) rfl (by simp [zero]) (by decide +kernel)
    let a := jumpTo s (sitePC base 35)
    have aResult : Gpr.read a .a0 = some result := (Gpr.read_jump _ _ _).trans haveResult
    have aDeadline : Gpr.read a .s0 = some deadline := (Gpr.read_jump _ _ _).trans haveDeadline
    have whereWrite : datum a (.Regidx (.a0 : Gpr).number) = result := by
      simp [datum, Gpr.number, Gpr.read] at aResult ⊢
      rw [aResult]
      rfl
    obtain ⟨store, done⟩ := at35.storeAt (j:=36) entry .s0 .a0 deadline result 16
      ((Gpr.read_prepared _ _ _ _).trans aResult) ((Gpr.read_prepared _ _ _ _).trans aDeadline)
      rfl rfl whereWrite (owned zero) (aligned zero)
    let t := storeAdvance p base 35 a (result + 16#64) deadline (sitePC base 36)
    refine ⟨t, ?_, done, ?_, ?_, ?_⟩
    · simpa [payloadTrace, zero] using branch.append store
    · intro reg
      exact (Gpr.read_store _ _ _ _ _ _ _ _).trans (Gpr.read_jump _ _ _)
    · intro impossible; exact (zero impossible).elim
    · intro _; rfl


theorem payload_preserves_word {p : Placement} {initial s t : Machine} {base result deadline address : Address}
    (entry : FrameEntry p initial base)
    (owned : ∀ i < 8, CanWrite p initial (result + 16#64 + BitVec.ofNat 64 i))
    (aligned : (result + 16#64).toNat % 8 = 0)
    (apart : ∀ i < 8, ∀ j < 8, p.physical (address + BitVec.ofNat 64 i) ≠
      p.physical (result + 16#64 + BitVec.ofNat 64 j))
    (memory : t.mem = (Discv5.Bucket.RISCV64.patchWord s (p.physical (result + 16#64)) deadline).mem) :
    readWord p t address = readWord p s address := by
  unfold readWord Discv5.Action.RISCV64.readWord
  apply mappedBytes_equal
  intro i hi
  change (t.mem[(p.physical (address + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [memory]
  have apart' : ∀ j < 8, p.physical (address + BitVec.ofNat 64 i) ≠
      p.physical (result + 16#64) + BitVec.ofNat 64 j := by
    intro j hj
    rw [← entry.platform.contiguous (result + 16#64) owned aligned j hj]
    exact apart i hi j hj
  rw [Discv5.Bucket.RISCV64.patch_word_outside apart']
  rfl

end Discv5.Wakeup.RISCV64
