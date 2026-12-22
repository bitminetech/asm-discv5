import Proofs.Discv5ActionRISCV64Invoke
import Proofs.Discv5ZeroRISCV64Replay

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer pushState push_sp word_regs)

set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

theorem child_kept {u v : Machine} (kept : Discv5.Zero.RISCV64.Kept u v) : Kept u v := by
  refine ⟨?_, kept.tags, kept.effects, kept.counter, kept.choice⟩
  intro r preserved
  apply kept.regs r
  cases r <;> first | rfl | contradiction

theorem caller_keeps_zero {p : Placement} {s u v : Machine}
    (caller : Frame p s u) (kept : Discv5.Zero.RISCV64.Kept u v)
    (ordinary : RAMFrame p.ordinary u v) : Stable p s v :=
  ⟨caller.stable.1.trans (child_kept kept), caller.stable.2.trans ordinary⟩

theorem output_owned {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (fits : size s ≤ available p s)
    (addr : Address) (inside : (outputRegion p s).Contains addr) : (bufferLoan p s).Contains addr := by
  let i := addr.toNat - (output p s).toNat
  change (output p s).toNat ≤ addr.toNat ∧ addr.toNat < (output p s).toNat + size s at inside
  have hit : i < size s := by unfold i; omega
  have less : i < 2^64 := by have := addr.isLt; unfold i; omega
  have total : (output p s).toNat + i = addr.toNat := by unfold i; omega
  have address : output p s + BitVec.ofNat 64 i = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt less, total, Nat.mod_eq_of_lt addr.isLt]
  exact address ▸ output_span entry fits i hit

theorem entered_pc (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .PC = some (target base) := read_put _ _ _

theorem entered_link (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .x1 = some (resume base) :=
  (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem entered_args (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .x10 = some (output p s) ∧
    (entered p s base).regs.get? .x11 = some (argSize s) := by
  constructor
  · simp only [entered, secondArg, firstArg, intoReg, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · simp only [entered, secondArg, intoReg, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

theorem child_output (p : Placement) (s : Machine) (base : Address) :
    Discv5.Zero.RISCV64.output (entered p s base) = outputRegion p s := by
  have a := (entered_args p s base).1
  have b := (entered_args p s base).2
  simp only [Discv5.Zero.RISCV64.output, Discv5.StoreBE.RISCV64.pointer, Discv5.Zero.RISCV64.count,
    outputRegion, a, b, Option.getD_some, size]

theorem child_loaded {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (entered p s base)) :
    Discv5.Zero.RISCV64.CodeLoaded (zeroPlacement p) (entered p s base) (target base) := by
  intro j fit
  have proof := entry.childLoaded j fit
  have owned : (calleeCode base).Contains (target base + BitVec.ofNat 64 j) := by
    have length : j + 1 ≤ (calleeCode base).size := by
      change j < 14 at fit
      change j + 1 ≤ 16
      omega
    simpa using region_span entry.childValid length 0 (by decide)
  have same := code_unchanged entry frame (.inr owned)
  exact same.trans proof

theorem entered_sp (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .x2 = some (stack s).base := by
  simp only [entered, secondArg, firstArg, storedCount, afterStore, intoReg, advance, Gpr.write]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [word_regs]
  simp only [readyCount, atOutput, firstReserved, afterCapacity, testState, minusCount, minusHeader,
    capacityLoaded, countLoaded, bufferLoaded, prepArgs, intoReg, advance, Gpr.write]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  exact push_sp p s base 13

theorem inner_link (p : Placement) (s : Machine) (base : Address) :
    Discv5.StoreBE.RISCV64.link (entered p s base) = resume base := by
  simp only [Discv5.StoreBE.RISCV64.link, entered_link, Option.getD_some]

theorem child_base_aligned {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) : (target base).toNat % 4 = 0 := by
  have targetNat : (target base).toNat = base.toNat - 5536 := BitVec.toNat_sub_of_le entry.childBelow
  have aligned := entry.alignment
  have bound := entry.childBelow
  rw [targetNat]
  omega

theorem resume_owned {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) : (callerCode base).Contains (resume base) := by
  have span := body_span entry.callerValid (off := 78) (width := 1) (by decide)
  simpa using span 0 (by decide)

theorem resume_even {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) : Sail.BitVec.access (resume base) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have valid := entry.callerValid
  change base.toNat + 120 ≤ 2^64 at valid
  have limit : base.toNat + 78 < 2^64 := by omega
  have aligned := entry.alignment
  unfold resume
  rw [BitVec.toNat_add]
  change (base.toNat + 78) % 2^64 % 2 = 0
  rw [Nat.mod_eq_of_lt limit, Nat.add_mod, ← Nat.mod_mod_of_dvd base.toNat (by decide : 2 ∣ 4), aligned]

theorem zero_entry {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (entered p s base)) (fits : size s ≤ available p s) :
    Discv5.Zero.RISCV64.Entry (zeroPlacement p) p.ordinary (target base) (entered p s base) := by
  let u := entered p s base
  have user : u.regs.get? .cur_privilege = some .User :=
    (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have separate : (calleeCode base).Disjoint (outputRegion p s) := by
    intro a code out
    exact (entry.bufferApart a (output_owned entry fits a out)).1 (.inr code)
  have boundary : Discv5.Zero.RISCV64.LinuxBoundary (zeroPlacement p) p.ordinary u (target base) := by
    refine ⟨user, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v kept
      exact entry.platform.profile v (frame.stable.1.trans (child_kept kept))
    · intro v kept ram a n ok _ span
      rcases ok with rfl | rfl
      · exact entry.platform.fetch v (caller_keeps_zero frame kept ram) a 2 (.inl rfl) (.inr span)
      · exact entry.platform.fetch v (caller_keeps_zero frame kept ram) a 4 (.inr rfl) (.inr span)
    · intro v kept ram a write
      rw [child_output] at write
      exact entry.platform.writeByte v (caller_keeps_zero frame kept ram) a (output_owned entry fits a write)
    · intro a text
      exact entry.platform.execGrant a (.inr text)
    · intro a write
      rw [child_output] at write
      exact entry.platform.writeGrant a (.inr (output_owned entry fits a write))
    · intro a write
      rw [child_output] at write
      exact entry.platform.normal a (.inr (output_owned entry fits a write))
    · intro a b ca out
      rw [child_output] at out
      exact entry.platform.readBlind a b (.inl (.inr ca)) (.inr (output_owned entry fits b out))
    · intro a b fa fb eq
      rw [child_output] at fa fb
      exact entry.platform.writeDistinct a b (.inr (output_owned entry fits a fa))
        (.inr (output_owned entry fits b fb)) eq
  refine ⟨boundary, child_loaded entry frame, entry.childValid, ?_, ?_, child_base_aligned entry,
    entered_pc p s base, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [child_output]
    exact output_valid entry fits
  · rw [child_output]
    exact separate
  · simp only [Discv5.StoreBE.RISCV64.pointer, (entered_args p s base).1, Option.getD_some]
  · simp only [Discv5.Zero.RISCV64.count, (entered_args p s base).2, Option.getD_some]
  · refine ⟨(stack s).base, entered_sp p s base, ?_⟩
    have nat := stack_nat entry
    have sp := entry.stackAligned
    have enough := entry.stackLower
    rw [nat]
    omega
  · rw [inner_link]
    exact entered_link p s base
  · rw [inner_link]
    exact resume_even entry
  · rw [inner_link]
    exact entry.platform.execGrant _ (.inl (resume_owned entry))
  · rw [inner_link]
    exact fun found => entry.codeApart _ found (resume_owned entry)

def childTrace (p : Placement) (s : Machine) (base : Address) : List Discv5.Zero.RISCV64.Access :=
  Discv5.Zero.RISCV64.publicTrace (target base) (output p s) (size s)

theorem child_run {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s (entered p s base)) (fits : size s ≤ available p s) :
    ∃ v, Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v (childTrace p s base) := by
  let u := entered p s base
  have e := zero_entry entry frame fits
  have loaded : Discv5.Zero.RISCV64.LoadedFrame (zeroPlacement p) p.ordinary (target base) u u :=
    ⟨.refl u, .refl _ _, e.loaded⟩
  have bytes : Span (Discv5.Zero.RISCV64.output u) (output p s) (size s) := by
    change Span (Discv5.Zero.RISCV64.output (entered p s base)) _ _
    rw [child_output]
    have spare : 0 + size s ≤ (outputRegion p s).size := by
      change 0 + size s ≤ size s
      omega
    simpa [outputRegion] using region_span (output_valid entry fits) spare
  have count : u.regs.get? .x11 = some (BitVec.ofNat 64 (size s)) := by
    have regs := (entered_args p s base).2
    simpa only [size, BitVec.ofNat_toNat, BitVec.setWidth_eq] using regs
  obtain ⟨v, run, _, _, _, returned, _, _⟩ :=
    Discv5.Zero.RISCV64.fill_call e loaded (output p s) (size s) (argSize s).isLt
      e.starts (entered_args p s base).1 count bytes
  exact ⟨v, run.erase, returned⟩

theorem child_frame {p : Placement} {extent : Nat} {s v : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (frame : Frame p s (entered p s base)) (fits : size s ≤ available p s)
    {trace : List Discv5.Zero.RISCV64.Access}
    (ran : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v trace) :
    Frame p s v := by
  have boundary := zero_entry entry frame fits
  have kept := (callee.abi (zeroPlacement p) p.ordinary (target base) _ v trace boundary ran).1
  have preserves := (callee.memorySafety (zeroPlacement p) p.ordinary (target base) _ v trace boundary ran).2
  refine ⟨caller_keeps_zero frame kept preserves.1, ?_, frame.present.trans (.zero boundary ran)⟩
  intro physical outside
  have notBacking : ¬Discv5.Zero.RISCV64.Backing (zeroPlacement p) (entered p s base) physical.toNat := by
    rintro ⟨i, hi, equal⟩
    have ptr : Discv5.StoreBE.RISCV64.pointer (entered p s base) = output p s := by
      simp only [Discv5.StoreBE.RISCV64.pointer, (entered_args p s base).1, Option.getD_some]
    rw [child_output] at hi
    rw [ptr] at equal
    exact outside ⟨_, .inr (output_span entry fits i hi), BitVec.eq_of_toNat_eq equal⟩
  exact (preserves.2 _ notBacking).trans (frame.outside _ outside)

end Discv5.Action.RISCV64
