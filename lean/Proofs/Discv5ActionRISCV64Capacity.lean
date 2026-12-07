import Proofs.Discv5ActionRISCV64Header
import Proofs.Discv5BucketRISCV64Adjust

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access add_immediate)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def remainingWord (p : Placement) (s : Machine) : Address := BitVec.ofNat 64 (available p s)

theorem remaining_nat (p : Placement) (s : Machine) :
    (remainingWord p s).toNat = available p s := by
  have limit : capacity p s < 2^64 := (readWord p s (buffer p s)).isLt
  unfold remainingWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold available; omega)]

theorem remaining_word {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) :
    readWord p s (buffer p s) - 24#64 - readWord p s (countField p s) = remainingWord p s := by
  have fit := header_fits entry
  change 24 + used p s ≤ capacity p s at fit
  have room : 24#64 ≤ readWord p s (buffer p s) := by change 24 ≤ capacity p s; omega
  have count : readWord p s (countField p s) ≤ readWord p s (buffer p s) - 24#64 := by
    change used p s ≤ (readWord p s (buffer p s) - 24#64).toNat
    rw [BitVec.toNat_sub_of_le room]
    change used p s ≤ capacity p s - 24
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le count, BitVec.toNat_sub_of_le room, remaining_nat]
  rfl

theorem immediate_at {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s u) (i : SiteIndex)
    (pc : u.regs.get? .PC = some (sitePC base i)) (src dst : Gpr) (imm : BitVec 12) (a v : Address)
    (shape : (siteAt i).scalar = .ITYPE (imm, .Regidx src.number, .Regidx dst.number, .ADDI))
    (read : src.read u = some a) (value : a + imm.signExtend 64 = v) :
    Replay base (link s) u [observed u (sitePC base i) (siteAt i)] (intoReg base i u dst v) := by
  apply retire_write entry frame i pc
  rw [shape]
  let ready := advance base i u
  have source := Gpr.run_read ready src a ((read_after_advance base i u src).trans read)
  have written : (wX_bits (.Regidx dst.number) (a + imm.signExtend 64)).run ready = .ok () (dst.write ready v) :=
    value.symm ▸ Gpr.run_write ready dst v
  exact add_immediate imm _ _ a source written

theorem subtract_at {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s u) (i : SiteIndex)
    (pc : u.regs.get? .PC = some (sitePC base i)) (lhs rhs dst : Gpr) (a b v : Address)
    (shape : (siteAt i).scalar = .RTYPE (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, .SUB))
    (first : lhs.read u = some a) (second : rhs.read u = some b) (value : a - b = v) :
    Replay base (link s) u [observed u (sitePC base i) (siteAt i)] (intoReg base i u dst v) := by
  apply retire_write entry frame i pc
  rw [shape]
  let ready := advance base i u
  have result := sub_word (u := ready) lhs rhs dst a b
    ((read_after_advance base i u lhs).trans first) ((read_after_advance base i u rhs).trans second)
  exact result.trans (congrArg (fun x : Address =>
    EStateM.Result.ok (ExecutionResult.Retire_Success ()) (dst.write ready x)) value)

def minusHeader (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 20 (capacityLoaded p s base) .x6 (readWord p s (buffer p s) - 24#64)

def minusCount (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 21 (minusHeader p s base) .x6 (remainingWord p s)

def testState (p : Placement) (s : Machine) (base : Address) : Machine :=
  intoReg base 22 (minusCount p s base) .x10 0

def afterCapacity (p : Placement) (s : Machine) (base : Address) : Machine :=
  let u := testState p s base
  let pc := if available p s < size s then returnPath base else fallPC base 23
  put (put u .nextPC pc) .PC pc

theorem count_loaded (p : Placement) (s : Machine) (base : Address) :
    (.x5 : Gpr).read (minusHeader p s base) = some (readWord p s (countField p s)) := by
  simp only [minusHeader, capacityLoaded, countLoaded, intoReg, Gpr.read, Gpr.write, advance]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem test_args (p : Placement) (s : Machine) (base : Address) :
    (.x6 : Gpr).read (testState p s base) = some (remainingWord p s) ∧
    (.x18 : Gpr).read (testState p s base) = some (argSize s) := by
  constructor
  · simp only [testState, minusCount, intoReg, Gpr.read, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · simp only [testState, minusCount, minusHeader, capacityLoaded, countLoaded, bufferLoaded, prepArgs,
      intoReg, Gpr.read, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

theorem tested_capacity {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (capacityLoaded p s base)) :
    Replay base (link s) (capacityLoaded p s base) [plain base 20, plain base 21, plain base 22] (testState p s base) ∧
    Frame p s (testState p s base) := by
  let u := capacityLoaded p s base
  let a := minusHeader p s base
  let b := minusCount p s base
  have pc20 : u.regs.get? .PC = some (sitePC base 20) :=
    (read_put _ .PC (fallPC base 19)).trans (congrArg some (address_eq base 19 20 rfl))
  have effect20 : readWord p s (buffer p s) + (-24#12).signExtend 64 = readWord p s (buffer p s) - 24#64 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  have aPath := immediate_at entry frame 20 pc20 .x6 .x6 (-24#12) _ _ rfl (loaded_limit p s base) effect20
  have aFrame := IntoReg.frame frame base 20 .x6 (readWord p s (buffer p s) - 24#64) (by decide)
  have pc21 : a.regs.get? .PC = some (sitePC base 21) :=
    (read_put _ .PC (fallPC base 20)).trans (congrArg some (address_eq base 20 21 rfl))
  have aRead : (.x6 : Gpr).read a = some (readWord p s (buffer p s) - 24#64) := by
    simp only [a, minusHeader, intoReg, Gpr.read, Gpr.write]
    rw [read_put_other _ _ _ _ (by decide), read_put]
  have bPath := subtract_at (u := a) entry aFrame 21 pc21 .x6 .x5 .x6 _ _ _ rfl aRead (count_loaded p s base)
    (remaining_word entry)
  have bFrame := IntoReg.frame aFrame base 21 .x6 (remainingWord p s) (by decide)
  have pc22 : b.regs.get? .PC = some (sitePC base 22) :=
    (read_put _ .PC (fallPC base 21)).trans (congrArg some (address_eq base 21 22 rfl))
  have last := immediate_at (u := b) entry bFrame 22 pc22 .zero .x10 0 0 0 rfl rfl rfl
  exact ⟨aPath.append (bPath.append last), IntoReg.frame bFrame base 22 .x10 0 (by decide)⟩

theorem capacity_branch {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (testState p s base)) :
    Replay base (link s) (testState p s base) [plain base 23] (afterCapacity p s base) ∧
    Frame p s (afterCapacity p s base) := by
  let u := testState p s base
  let ready := advance base 23 u
  let dst := if available p s < size s then returnPath base else fallPC base 23
  have here : u.regs.get? .PC = some (sitePC base 23) :=
    (read_put _ .PC (fallPC base 22)).trans (congrArg some (address_eq base 22 23 rfl))
  have readyPC : ready.regs.get? .PC = some (sitePC base 23) := by
    change (put u .nextPC _).regs.get? .PC = _
    rw [read_put_other _ _ _ _ (by decide), here]
  have projection := frame.put .nextPC (fallPC base 23) (by decide)
  have extended : sitePC base 23 + (34 : BitVec 13).signExtend 64 = returnPath base := by
    change base + 54#64 + 34#64 = base + 88#64
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 23 + (34 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [extended]
    apply halfword_aligned_of_toNat
    have cap := entry.callerValid
    change base.toNat + 120 ≤ 2^64 at cap
    have align := entry.alignment
    unfold returnPath
    rw [BitVec.toNat_add]
    change (base.toNat + 88) % 2^64 % 2 = 0
    have limit : base.toNat + 88 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt limit]
    rw [Nat.add_mod, ← Nat.mod_mod_of_dvd base.toNat (by decide : 2 ∣ 4), align]
  have ⟨room, request⟩ := test_args p s base
  have jumped := branch_word (u := ready) 34 (sitePC base 23) (remainingWord p s) (argSize s) .x6 .x18 readyPC
    ((read_after_advance base 23 u .x6).trans room) ((read_after_advance base 23 u .x18).trans request)
    aligned (entry.platform.profile ready projection.stable.1).1
  have effect : (Discv5.Bucket.RISCV64.executeScalar (siteAt 23).scalar).run ready =
      .ok (.Retire_Success ()) (put u .nextPC dst) := by
    change (Discv5.Bucket.RISCV64.executeScalar (.BTYPE (34, .Regidx 18, .Regidx 6, .BLTU))).run ready = _
    refine jumped.trans ?_
    rw [remaining_nat, extended]
    change (EStateM.Result.ok (ExecutionResult.Retire_Success ()) (if available p s < size s then put ready .nextPC (returnPath base) else ready)) = _
    by_cases short : available p s < size s
    · simp only [dst, if_pos short]
      exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (Discv5.Bucket.RISCV64.put_replace _ .nextPC _ _)
    · simp only [dst, if_neg short]
      rfl
  have run := retire_at entry frame (site_mem 23) here effect (read_put u .nextPC dst)
  exact ⟨run, (frame.put .nextPC dst (by decide)).put .PC dst (by decide)⟩

end Discv5.Action.RISCV64
