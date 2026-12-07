import Proofs.Discv5LocalRecordRISCV64Capacity
import Proofs.Discv5ActionRISCV64Reserve

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access executeScalar patchWord word_regs)

set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem output_loan_valid {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) : (bufferLoan p s).Valid := by
  have bound := entry.bufferValid
  have room : 24 + originSize p s ≤ bufferSize p s := fits
  change (bufferRoot s + 8#64).toNat + (bufferSize p s - 8) ≤ 2^64
  rw [BitVec.toNat_add_of_lt (show (bufferRoot s).toNat + 8 < 2^64 by omega)]
  change (bufferRoot s).toNat + 8 + (bufferSize p s - 8) ≤ 2^64
  omega

theorem output_alignment {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (off : Nat) (multiple : off % 8 = 0) (small : off < 2^64) :
    (bufferRoot s + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have start := entry.bufferAligned
  omega

def stored (p : Placement) (base : Address) (i j : Fin 46) (s : Machine) (addr value : Address) : Machine :=
  put (patchWord (prepared base i s) (p.physical addr) value) .PC (sitePC base j)

theorem store_at {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 46}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (dst src : Gpr) (pointer value : Address) (imm : BitVec 12) (addr : Address)
    (ptr : dst.read (prepared base i s) = some pointer)
    (data : src.read (prepared base i s) = some value)
    (opcode : (siteAt i).scalar = .STORE (imm, .Regidx src.number, .Regidx dst.number, 8))
    (address : pointer + imm.signExtend 64 = addr)
    (owned : ∀ k < 8, CanWrite p initial (addr + BitVec.ofNat 64 k))
    (aligned : addr.toNat % 8 = 0)
    (following : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j)
    (obs : observed s (sitePC base i) (siteAt i) = event base i addr) :
    BodyReplay base (link initial) s [event base i addr] (stored p base i j s addr value) ∧
      Frame p initial (stored p base i j s addr value) := by
  let advance := prepared base i s
  have ready : Frame p initial advance := frame.put .nextPC _ (by decide)
  have word := entry.platform.writeWord advance ready.stable addr owned aligned
  have execute : (executeScalar (siteAt i).scalar).run advance =
      .ok (.Retire_Success ()) (patchWord advance (p.physical addr) value) := by
    rw [opcode]
    exact Discv5.Action.RISCV64.execute_store _ _ imm word aligned (dst.run_read _ _ ptr) address
      (src.run_read _ _ data)
  have next : (patchWord advance (p.physical addr) value).regs.get? .nextPC = some (sitePC base j) := by
    rw [word_regs]
    exact (read_put _ _ _).trans (congrArg some following)
  have step := step_with_entry entry frame (site_mem i) pc execute next
  change BodyReplay base (link initial) s [observed s (sitePC base i) (siteAt i)]
    (stored p base i j s addr value) at step
  rw [obs] at step
  exact ⟨step, (ready.writeWord entry owned aligned).put .PC _ (by decide)⟩

def offsetValue (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 23 (checkedLength p s base) .x6 24 (sitePC base 24)

def offsetStored (p : Placement) (s : Machine) (base : Address) : Machine :=
  stored p base 24 25 (offsetValue p s base) (bufferRoot s + 8#64) 24

def countStored (p : Placement) (s : Machine) (base : Address) : Machine :=
  stored p base 25 26 (offsetStored p s base) (bufferRoot s + 16#64) (lengthWord p s)

def headerTrace (s : Machine) (base : Address) : List Access :=
  [event base 23, event base 24 (bufferRoot s + 8#64), event base 25 (bufferRoot s + 16#64)]

theorem offset_span {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) : Span (bufferLoan p s) (bufferRoot s + 8#64) 8 := by
  have room : 24 + originSize p s ≤ bufferSize p s := fits
  have fit : 0 + 8 ≤ (bufferLoan p s).size := by change 0 + 8 ≤ bufferSize p s - 8; omega
  have span := bounded_span (output_loan_valid entry fits) fit
  simpa only [BitVec.add_zero] using span

theorem count_span {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) : Span (bufferLoan p s) (bufferRoot s + 16#64) 8 := by
  have room : 24 + originSize p s ≤ bufferSize p s := fits
  have fit : 8 + 8 ≤ (bufferLoan p s).size := by change 8 + 8 ≤ bufferSize p s - 8; omega
  have h := bounded_span (output_loan_valid entry fits) fit
  change Span (bufferLoan p s) (bufferRoot s + 8#64 + 8#64) 8 at h
  simpa only [BitVec.add_assoc] using h

theorem output_header {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (fits : Fits p s) (start : Cursor p s base 23 (checkedLength p s base)) :
    BodyReplay base (link s) (checkedLength p s base) (headerTrace s base) (countStored p s base) ∧
      Frame p s (countStored p s base) := by
  have room : 24 + originSize p s ≤ bufferSize p s := fits
  have enough : decide (¬Fits p s) = false := decide_eq_false (fun h => h fits)
  have header : ¬bufferSize p s < headerSize := by change ¬bufferSize p s < 24; omega
  have notSmall : decide (bufferSize p s < headerSize) = false := decide_eq_false header
  obtain ⟨set, raw⟩ := start.addAt (j := 24) entry .x6 .zero 0 24 rfl rfl rfl
  have c24 : Cursor p s base 24 (offsetValue p s base) := raw
  have ptr24 : Gpr.read (prepared base 24 (offsetValue p s base)) .x18 = some (bufferRoot s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, offsetValue, checkedLength, availableReg,
      checkedHeader, branchAdvance, branchPrepared, enough, notSmall, Bool.false_eq_true, if_false,
      headerReg, sizeLoaded, lengthLoaded, failureCode, savedBuffer, writeAdvance, Gpr.write, read_put_other, read_put]
  have data24 : Gpr.read (prepared base 24 (offsetValue p s base)) .x6 = some 24 := by
    simp (config := {decide := true}) only [Gpr.read, prepared, offsetValue, writeAdvance, Gpr.write,
      read_put_other, read_put]
  have obs24 : observed (offsetValue p s base) (sitePC base 24) (siteAt 24) =
      event base 24 (bufferRoot s + 8#64) := by
    have value : (offsetValue p s base).regs.get? .x18 = some (bufferRoot s) := by
      simpa only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)] using ptr24
    unfold observed event
    congr 1
    change ((offsetValue p s base).regs.get? .x18).getD 0 + 8#64 = _
    rw [value]
    rfl
  obtain ⟨first, f25⟩ := store_at (i := 24) (j := 25) entry c24.frame c24.pc .x18 .x6
    (bufferRoot s) 24 8 (bufferRoot s + 8#64) ptr24 data24 rfl rfl (fun j hj => .inr (offset_span entry fits j hj))
    (output_alignment entry 8 (by decide) (by decide)) (by
      change base + 56#64 + 4#64 = base + 60#64; rw [BitVec.add_assoc]; rfl) obs24
  have ptr25 : Gpr.read (prepared base 25 (offsetStored p s base)) .x18 = some (bufferRoot s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, offsetStored, stored, word_regs, read_put_other]
    exact (read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)).symm.trans ptr24
  have data25 : Gpr.read (prepared base 25 (offsetStored p s base)) .x19 = some (lengthWord p s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, offsetStored, stored, word_regs, read_put_other,
      offsetValue, checkedLength, availableReg, checkedHeader, branchAdvance, branchPrepared, enough, notSmall,
      Bool.false_eq_true, if_false, headerReg, sizeLoaded, lengthLoaded, writeAdvance, Gpr.write, read_put]
  have obs25 : observed (offsetStored p s base) (sitePC base 25) (siteAt 25) =
      event base 25 (bufferRoot s + 16#64) := by
    have value : (offsetStored p s base).regs.get? .x18 = some (bufferRoot s) := by
      simpa only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)] using ptr25
    unfold observed event
    congr 1
    change ((offsetStored p s base).regs.get? .x18).getD 0 + 16#64 = _
    rw [value]
    rfl
  have pc25 : (offsetStored p s base).regs.get? .PC = some (sitePC base 25) := read_put _ _ _
  obtain ⟨second, f26⟩ := store_at (i := 25) (j := 26) entry f25 pc25 .x18 .x19
    (bufferRoot s) (lengthWord p s) 16 (bufferRoot s + 16#64) ptr25 data25 rfl rfl (fun j hj => .inr (count_span entry fits j hj))
    (output_alignment entry 16 (by decide) (by decide)) (by
      change base + 60#64 + 4#64 = base + 64#64; rw [BitVec.add_assoc]; rfl) obs25
  exact ⟨set.append (first.append second), f26⟩

end Discv5.LocalRecord.RISCV64
