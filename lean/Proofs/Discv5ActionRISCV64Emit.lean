import Proofs.Discv5ActionRISCV64Restore

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access word_regs patchWord slotAddress snapshot stack view)

set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

def writtenSize (p : Placement) (s : Machine) (base : Address) (u : Machine) : Machine :=
  afterStore p base 31 u (output p s) (argSize s)

def writtenKind (p : Placement) (s : Machine) (base : Address) (u : Machine) : Machine :=
  afterStore p base 32 (writtenSize p s base u) (output p s + 8#64) (argKind s)

def emitted (p : Placement) (s : Machine) (base : Address) (u : Machine) : Machine :=
  intoReg base 33 (writtenKind p s base u) .x10 (output p s)

def emitTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  [accessed base 31 (output p s), accessed base 32 (output p s + 8#64), plain base 33]

theorem output_slice {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (fits : size s ≤ available p s) (off : Nat) (bound : off + 8 ≤ actionHeader) :
    Span (bufferLoan p s) (output p s + BitVec.ofNat 64 off) 8 := by
  intro i hi
  have minSize := entry.requestHeader
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact output_span entry fits (off + i) (by omega)

theorem kind_aligned {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (fits : size s ≤ available p s) :
    (output p s + 8#64).toNat % 8 = 0 := by
  have needs := entry.requestHeader
  have valid := output_valid entry fits
  change (output p s).toNat + size s ≤ 2^64 at valid
  exact aligned_offset (off := 8) (by unfold actionHeader at needs; omega) (output_align entry fits) (by decide)

theorem resume_registers (p : Placement) (s : Machine) (base : Address) :
    (.x20 : Gpr).read (entered p s base) = some (output p s) ∧
    (.x18 : Gpr).read (entered p s base) = some (argSize s) ∧
    (.x9 : Gpr).read (entered p s base) = some (argKind s) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [entered, secondArg, firstArg, intoReg, Gpr.read, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (stored_args p s base).1
  · simp only [entered, secondArg, intoReg, Gpr.read, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (stored_args p s base).2
  · simp only [entered, secondArg, firstArg, storedCount, afterStore, intoReg, Gpr.read, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [word_regs]
    simp only [readyCount, atOutput, firstReserved, afterCapacity, testState, minusCount, minusHeader, capacityLoaded, countLoaded,
      bufferLoaded, prepArgs, intoReg, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

theorem emitted_pc (p : Placement) (s : Machine) (base : Address) (u : Machine) :
    (emitted p s base u).regs.get? .PC = some (returnPath base) :=
  (IntoReg.pc base 33 (writtenKind p s base u) .x10 (output p s)).trans
    (congrArg some (by change base + 86#64 + 2#64 = base + 88#64; rw [BitVec.add_assoc]; rfl))

theorem store_keeps (p : Placement) (base : Address) (i : SiteIndex) (u : Machine) (addr value : Address)
    (r : Register) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (afterStore p base i u addr value).regs.get? r = u.regs.get? r := by
  unfold afterStore advance
  rw [read_put_other _ _ _ _ notPC, word_regs, read_put_other _ _ _ _ notNext]

theorem emit_record {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (space : size s ≤ available p s)
    {trace : List Discv5.Zero.RISCV64.Access}
    (ran : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) u trace) :
    Replay base (link s) u (emitTrace p s base) (emitted p s base u) ∧
    Frame p s (emitted p s base u) := by
  have abi := callee.abi (zeroPlacement p) p.ordinary (target base) _ u trace (zero_entry entry before space) ran
  have frame := child_frame callee entry before space ran
  obtain ⟨ptr, n, kind⟩ := resume_registers p s base
  have baseReg : (.x20 : Gpr).read u = some (output p s) := (abi.1.regs .x20 rfl).trans ptr
  have sizeReg : (.x18 : Gpr).read u = some (argSize s) := (abi.1.regs .x18 rfl).trans n
  have kindReg : (.x9 : Gpr).read u = some (argKind s) := (abi.1.regs .x9 rfl).trans kind
  have there : u.regs.get? .PC = some (sitePC base 31) := abi.2.trans (congrArg some (inner_link p s base))
  have low : Span (bufferLoan p s) (output p s) 8 := by
    simpa using output_slice entry space 0 (by decide)
  have high : Span (bufferLoan p s) (output p s + 8#64) 8 := output_slice entry space 8 (by decide)
  have zeroAdd : output p s + (0 : BitVec 12).signExtend 64 = output p s := BitVec.add_zero _
  have owns0 (i : Nat) (fit : i < 8) : CanWrite p s (output p s + BitVec.ofNat 64 i) := .inr (low i fit)
  obtain ⟨step31, frame31⟩ := store_at entry frame 31 there .x20 .x18 0 rfl (output p s) (output p s) (argSize s)
    baseReg sizeReg zeroAdd owns0 (output_align entry space)
  let v := writtenSize p s base u
  have pc32 : v.regs.get? .PC = some (sitePC base 32) :=
    (read_put _ .PC _).trans (congrArg some (address_eq base 31 32 rfl))
  have base32 : (.x20 : Gpr).read v = some (output p s) :=
    (store_keeps p base 31 u _ _ .x20 (by decide) (by decide)).trans baseReg
  have kind32 : (.x9 : Gpr).read v = some (argKind s) :=
    (store_keeps p base 31 u _ _ .x9 (by decide) (by decide)).trans kindReg
  obtain ⟨step32, frame32⟩ := store_at (u := v) entry frame31 32 pc32 .x20 .x9 8 rfl
    (output p s) (output p s + 8#64) (argKind s) base32 kind32 rfl
    (fun j hj => .inr (high j hj)) (kind_aligned entry space)
  let w := writtenKind p s base u
  have pc33 : w.regs.get? .PC = some (sitePC base 33) :=
    (read_put _ .PC _).trans (congrArg some (address_eq base 32 33 rfl))
  have result : (.x20 : Gpr).read w = some (output p s) :=
    (store_keeps p base 32 v _ _ .x20 (by decide) (by decide)).trans base32
  have finish := move_at (u := w) entry frame32 33 pc33 .x20 .x10 _ rfl result
  have b31 : (u.regs.get? .x20).getD 0 = output p s := congrArg (fun r : Option Address => r.getD 0) baseReg
  have b32 : (v.regs.get? .x20).getD 0 = output p s := congrArg (fun r : Option Address => r.getD 0) base32
  have seen31 : observed u (sitePC base 31) (siteAt 31) = accessed base 31 (output p s) := by
    change Discv5.Bucket.RISCV64.observe (sitePC base 31) (siteAt 31) ((u.regs.get? .x20).getD 0 + 0#64) = _
    rw [b31, BitVec.add_zero]
    rfl
  have seen32 : observed v (sitePC base 32) (siteAt 32) = accessed base 32 (output p s + 8#64) := by
    change Discv5.Bucket.RISCV64.observe (sitePC base 32) (siteAt 32) ((v.regs.get? .x20).getD 0 + 8#64) = _
    rw [b32]
    rfl
  rw [seen31] at step31
  rw [seen32] at step32
  exact ⟨step31.append (step32.append finish), IntoReg.frame frame32 base 33 .x10 _ (by decide)⟩

end Discv5.Action.RISCV64
