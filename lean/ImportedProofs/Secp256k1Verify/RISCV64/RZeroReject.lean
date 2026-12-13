import ImportedProofs.Secp256k1Verify.RISCV64.PublishPath

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModPow.RISCV64 (run read_word_of_agreement)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.RISCV64 (stepBound fetchRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem Entry.r_preserved {s t : CPU} (h : Entry s) (ret : LiftReturned s t) :
    digestWords t.mem (s.reg 12) = digestWords s.mem (s.reg 12) := by
  have frame (off : Nat) (fits : off + 8 ≤ 64) :=
    read_word_of_agreement s.mem t.mem (signature s) h.signatureValid
      (fun p hit => h.lift_return_outside ret p (fun stk => h.stackSignature p ⟨stk, hit⟩)) off fits
  have addr : (signature s).base = s.reg 12 := rfl
  have low := frame 0 (by decide)
  simp only [addr, BitVec.add_zero] at low
  simp only [digestWords, ← reverse_load_word]
  rw [low, ← addr, frame 8 (by decide), frame 16 (by decide), frame 24 (by decide)]

theorem Entry.reject_zero_r {s : CPU} (h : Entry s) (table : LiftTable s)
    (fetch : ∀ r, s.mem.canExec (fetchRegion (s.pc + 0x750#64) r).base (fetchRegion (s.pc + 0x750#64) r).bytes = true)
    (validKey : liftX (inputTag s) (inputX s) ≠ none)
    (zero : (digestWords s.mem (s.reg 12)).value = 0) :
    ∃ t out events, LiftReturned s t ∧ Replay (images s.pc) s events out ∧
      Finished s (run rZeroGate (loadedR t)) out ∧ out.mem.read64 (s.reg 13) = 0#64 ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (destination s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      events.length ≤ stepBound + 194 := by
  obtain ⟨t, firstEvents, first, ret, budget, _⟩ := h.lift_return table fetch
  have key : t.reg 10 = 0#64 := by
    rw [ret.status]
    rcases lifted : liftX (inputTag s) (inputX s) with _ | p
    · exact False.elim (validKey lifted)
    · rfl
  obtain ⟨r, read⟩ := h.read_r_stage first ret key
  let u := loadedR t
  let v := run rZeroGate u
  obtain ⟨z, checked⟩ := h.check_zero_r (first.append r) read
  have reject : v.pc = s.pc + 0x70e#64 := by
    rw [checked.pc, read.scalar, h.r_preserved ret, zero, if_pos rfl]
  have sp : v.reg 2 = s.reg 2 - 944#64 := (checked.registers 2 (by decide)).trans read.stack
  have dst : v.reg 20 = s.reg 13 := (checked.registers 20 (by decide)).trans read.output
  have ans : v.reg 21 = 0#64 := (checked.registers 21 (by decide)).trans read.result
  have memory : v.mem = t.mem := checked.memory.trans read.memory
  have prefixRun := (first.append r).append z
  obtain ⟨tail, finish⟩ := h.publish_and_leave prefixRun reject sp dst
    (fun i => by rw [memory]; exact h.lift_return_saved ret i)
  refine ⟨t, finished v, _, ret, prefixRun.append tail, finish, finish.resultWord.trans ans, ?_, ?_⟩
  · intro p outsideStack outsideOutput
    rw [finish.memory p outsideOutput, memory]
    exact h.lift_return_outside ret p outsideStack
  · simp only [rPrefixTrace, publishTrace, List.length_append]
    have length (ops : List Crypto.X25519.Invert.RISCV64.Op) (state : CPU) :
        (observations ops state).length = ops.length := by
      induction ops generalizing state with
      | nil => rfl
      | cons op tail ih => simp [observations, ih]
    simp only [length]
    have loads : (loadWords 19 0).length ≤ 148 := by decide +kernel
    change firstEvents.length + (1 + 1 + (loadWords 19 0).length) + 4 + (2 + 15) ≤ stepBound + 194
    omega

end Discv5.Imported.Secp256k1Verify.RISCV64
