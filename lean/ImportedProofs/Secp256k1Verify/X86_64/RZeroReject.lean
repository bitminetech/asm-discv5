import ImportedProofs.Secp256k1Verify.X86_64.PublishPath

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.X86_64 (byteView_read64)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (maxSteps)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem Entry.r_preserved {s t : Cpu} {a : Authority} (h : Entry s a) (ret : LiftReturned s t) :
    digestWords (byteView t.mem) (s.regs.get .rdx) = digestWords (byteView s.mem) (s.regs.get .rdx) := by
  have frame (off : Nat) (fits : off + 8 ≤ 64) :=
    read_word_of_agreement s.mem t.mem (signature s) h.signatureRead.extent
      (fun p hit => h.lift_return_outside ret p (fun stk => h.stackSignature p ⟨stk, hit⟩)) off fits
  have addr : (signature s).base = s.regs.get .rdx := rfl
  have low := frame 0 (by decide)
  simp only [addr, BitVec.add_zero] at low
  simp only [digestWords, ← reverse_load_word, ← byteView_read64]
  rw [low, ← addr, frame 8 (by decide), frame 16 (by decide), frame 24 (by decide)]

theorem Entry.reject_zero_r {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a)
    (validKey : liftX (inputTag s) (inputX s) ≠ none)
    (zero : (digestWords (byteView s.mem) (s.regs.get .rdx)).value = 0) :
    ∃ t out events, LiftReturned s t ∧ LinkedReplay (family s.rip) a s events out ∧
      Finished s (execute rZeroGate (loadedR t)) out ∧
      out.mem.readSize .q (s.regs.get .rcx) = 0#64 ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.read p = s.mem.read p) ∧
      events.length ≤ maxSteps + 50 := by
  obtain ⟨t, firstEvents, first, ret, budget, _⟩ := h.lift_return authorityScope
  have key : t.regs.get .rax = 0#64 := by
    rcases ret.status with success | failure
    · exact success
    · have contradiction := ret.value
      rw [failure, if_neg (by decide : (5#64 : Val) ≠ 0)] at contradiction
      rcases lifted : liftX (inputTag s) (inputX s) with _ | p
      · exact False.elim (validKey lifted)
      · simp [lifted] at contradiction
  let code := h.executable .verify
  obtain ⟨r, read⟩ := h.read_r_stage ret key (first.keeps_code code (h.code .verify))
  let u := loadedR t
  let v := execute rZeroGate u
  obtain ⟨z, checked⟩ := h.check_zero_r read ((first.append r).keeps_code code (h.code .verify))
  have reject : v.rip = s.rip + 0x453#64 := by
    rw [checked.pc, read.scalar, h.r_preserved ret, zero, if_pos rfl]
  have sp : v.regs.get .rsp = s.regs.get .rsp - 888#64 :=
    (checked.registers .rsp (by decide)).trans read.stack
  have dst : v.regs.get .rbx = s.regs.get .rcx :=
    (checked.registers .rbx (by decide)).trans read.output
  have ans : v.regs.get .rbp = 0#64 :=
    (checked.registers .rbp (by decide)).trans read.result
  have memory : v.mem = t.mem := checked.memory.trans read.memory
  have prefixRun := (first.append r).append z
  obtain ⟨tail, finish⟩ := h.publish_and_leave reject checked.live sp dst
    (by rw [memory]; exact h.lift_return_link ret)
    (fun i => by rw [memory]; exact h.lift_return_saved ret i)
    (prefixRun.keeps_code code (h.code .verify))
  refine ⟨t, finished v, _, ret, prefixRun.append tail, finish, finish.resultWord.trans ans, ?_, ?_⟩
  · intro p outsideStack outsideOutput
    rw [finish.memory p outsideOutput, memory]
    exact h.lift_return_outside ret p outsideStack
  · simp only [rPrefixTrace, publishTrace, List.length_append, parent_trace_length]
    change firstEvents.length + (2 + 1 + 8) + 5 + (2 + 8) ≤ maxSteps + 50
    omega

end Discv5.Imported.Secp256k1Verify.X86_64
