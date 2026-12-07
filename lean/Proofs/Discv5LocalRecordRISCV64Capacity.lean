import Proofs.Discv5LocalRecordRISCV64Prepare

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access executeScalar)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

def branchPrepared (base : Address) (i : Fin 46) (s : Machine) (dst : Address) (take : Bool) : Machine :=
  if take then put (prepared base i s) .nextPC dst else prepared base i s

def branchAdvance (base : Address) (i : Fin 46) (s : Machine) (dst fall : Address) (take : Bool) : Machine :=
  put (branchPrepared base i s dst take) .PC (if take then dst else fall)

theorem site_aligned {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (i : Fin 46) : Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  obtain ⟨even, small, _⟩ := geometry (site_mem i)
  have lim : base.toNat + 112 ≤ 2^64 := entry.callerValid
  have align := entry.alignment
  change (siteAt i).offset + 2 ≤ 110 at small
  apply halfword_aligned_of_toNat
  unfold sitePC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (siteAt i).offset < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (siteAt i).offset < 2^64)]
  omega

theorem Cursor.branchAt {p : Placement} {initial s : Machine} {base : Address} {i dest next : Fin 46}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (left right : Gpr) (a b : Address) (imm : BitVec 13)
    (first : left.read (prepared base i s) = some a) (second : right.read (prepared base i s) = some b)
    (opcode : (siteAt i).scalar = .BTYPE (imm, .Regidx right.number, .Regidx left.number, .BLTU))
    (jump : sitePC base i + imm.signExtend 64 = sitePC base dest)
    (fall : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base next) :
    let take := decide (a.toNat < b.toNat)
    let t := branchAdvance base i s (sitePC base dest) (sitePC base next) take
    BodyReplay base (link initial) s [event base i] t ∧ Cursor p initial base (if take then dest else next) t := by
  let u := prepared base i s
  let take := decide (a.toNat < b.toNat)
  let mid := branchPrepared base i s (sitePC base dest) take
  let target := if take then sitePC base dest else sitePC base next
  have pc : u.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans c.pc
  have uf : Frame p initial u := c.frame.put .nextPC _ (by decide)
  have comp := (entry.platform.profile u uf.stable.1).1
  have aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1 := by
    rw [jump]
    exact site_aligned entry dest
  have exec := Discv5.ENRTextDecode.RISCV64.branch_lower imm (.Regidx left.number) (.Regidx right.number)
    a b (sitePC base i) (left.run_read _ _ first) (right.run_read _ _ second) pc aligned comp
  have step : (executeScalar (siteAt i).scalar).run u = .ok (.Retire_Success ()) mid := by
    rw [opcode]
    change (execute_BTYPE imm (.Regidx right.number) (.Regidx left.number) .BLTU).run u = _
    rw [exec, jump]
    by_cases test : a.toNat < b.toNat <;> simp [mid, branchPrepared, take, test] <;> rfl
  have updated : mid.regs.get? .nextPC = some target := by
    by_cases test : a.toNat < b.toNat
    · simp only [mid, branchPrepared, take, test, decide_true, if_true, read_put, target]
    · simp only [mid, branchPrepared, take, test, decide_false, Bool.false_eq_true, if_false, target, prepared, read_put, fall]
  have trace := step_with_entry entry c.frame (site_mem i) c.pc step updated
  have noData : effectiveAddress s (siteAt i) = 0 := by simp [effectiveAddress, opcode]
  have obs : observed s (sitePC base i) (siteAt i) = event base i := by
    simp only [observed, noData, event]
  change BodyReplay base (link initial) s [observed s (sitePC base i) (siteAt i)]
    (branchAdvance base i s (sitePC base dest) (sitePC base next) take) at trace
  rw [obs] at trace
  refine ⟨trace, ?_⟩
  by_cases test : a.toNat < b.toNat
  · simp only [branchAdvance, branchPrepared, test, decide_true, if_true]
    refine ⟨(uf.put .nextPC _ (by decide)).put .PC _ (by decide), read_put _ _ _, ?_, c.memory⟩
    simp (config := {decide := true}) only [u, prepared, read_put_other, c.stack]
  · simp only [branchAdvance, branchPrepared, test, decide_false, Bool.false_eq_true, if_false]
    refine ⟨uf.put .PC _ (by decide), read_put _ _ _, ?_, c.memory⟩
    simp (config := {decide := true}) only [u, prepared, read_put_other, c.stack]

def headerReg (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 19 (sizeLoaded p s base) .x17 24 (sitePC base 20)

def checkedHeader (p : Placement) (s : Machine) (base : Address) : Machine :=
  branchAdvance base 20 (headerReg p s base) (sitePC base 31) (sitePC base 21)
    (decide (bufferSize p s < headerSize))

def available (p : Placement) (s : Machine) : Address := sizeWord p s - 24#64

def availableReg (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 21 (checkedHeader p s base) .x5 (available p s) (sitePC base 22)

def checkedLength (p : Placement) (s : Machine) (base : Address) : Machine :=
  branchAdvance base 22 (availableReg p s base) (sitePC base 31) (sitePC base 23)
    (decide (¬Fits p s))

def capacityTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  prepareTrace s base ++ [event base 19, event base 20] ++
    if bufferSize p s < headerSize then [] else [event base 21, event base 22]

theorem test_header {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    BodyReplay base (link s) s (prepareTrace s base ++ [event base 19, event base 20])
      (checkedHeader p s base) ∧
    Cursor p s base (if bufferSize p s < headerSize then 31 else 21) (checkedHeader p s base) := by
  obtain ⟨before, c19⟩ := prepare entry
  obtain ⟨mark, c20⟩ := c19.addAt (j := 20) entry .x17 .zero 0 24 rfl rfl rfl
  have ready : Cursor p s base 20 (headerReg p s base) := c20
  have left : Gpr.read (prepared base 20 (headerReg p s base)) .x5 = some (sizeWord p s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, headerReg, sizeLoaded, writeAdvance,
      Gpr.write, read_put, read_put_other]
  have right : Gpr.read (prepared base 20 (headerReg p s base)) .x17 = some 24 := by
    simp (config := {decide := true}) only [Gpr.read, prepared, headerReg, writeAdvance,
      Gpr.write, read_put, read_put_other]
  have dst : sitePC base 20 + (36#13).signExtend 64 = sitePC base 31 := by
    change base + 44#64 + 36#64 = base + 80#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨tested, after⟩ := ready.branchAt (dest := 31) (next := 21) entry .x5 .x17
    (sizeWord p s) 24 36 left right rfl dst (by
      change base + 44#64 + 4#64 = base + 48#64
      rw [BitVec.add_assoc]
      rfl)
  refine ⟨before.append (mark.append tested), ?_⟩
  change Cursor p s base (if decide (bufferSize p s < headerSize) then 31 else 21)
    (checkedHeader p s base) at after
  by_cases short : bufferSize p s < headerSize
  · rw [if_pos short]
    have yes : decide (bufferSize p s < headerSize) = true := decide_eq_true short
    simpa only [yes, if_true] using after
  · rw [if_neg short]
    have no : decide (bufferSize p s < headerSize) = false := decide_eq_false short
    simpa only [no, Bool.false_eq_true, if_false] using after

theorem available_nat {p : Placement} {s : Machine} (room : headerSize ≤ bufferSize p s) :
    (available p s).toNat = bufferSize p s - headerSize :=
  BitVec.toNat_sub_of_le room

theorem test_length {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (room : headerSize ≤ bufferSize p s)
    (start : Cursor p s base 21 (checkedHeader p s base)) :
    BodyReplay base (link s) (checkedHeader p s base) [event base 21, event base 22] (checkedLength p s base) ∧
      Cursor p s base (if Fits p s then 23 else 31) (checkedLength p s base) := by
  have small : ¬bufferSize p s < headerSize := Nat.not_lt.mpr room
  have no : decide (bufferSize p s < headerSize) = false := decide_eq_false small
  have left : Gpr.read (prepared base 21 (checkedHeader p s base)) .x5 = some (sizeWord p s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, checkedHeader, branchAdvance, branchPrepared,
      no, Bool.false_eq_true, if_false, headerReg, sizeLoaded, writeAdvance, Gpr.write, read_put, read_put_other]
  obtain ⟨subtract, c22⟩ := start.addAt (j := 22) entry .x5 .x5 (sizeWord p s) (-24) left rfl rfl
  have sub : sizeWord p s + (-24 : BitVec 12).signExtend 64 = available p s := by
    change sizeWord p s + (-24#64) = sizeWord p s - 24#64
    exact (BitVec.sub_eq_add_neg _ _).symm
  rw [sub] at subtract c22
  have ready : Cursor p s base 22 (availableReg p s base) := c22
  have haveLeft : Gpr.read (prepared base 22 (availableReg p s base)) .x5 = some (available p s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, availableReg, writeAdvance, Gpr.write,
      read_put, read_put_other]
  have haveRight : Gpr.read (prepared base 22 (availableReg p s base)) .x19 = some (lengthWord p s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, availableReg, checkedHeader, branchAdvance, branchPrepared,
      no, Bool.false_eq_true, if_false, headerReg, sizeLoaded, lengthLoaded, writeAdvance, Gpr.write,
      read_put, read_put_other]
  have dst : sitePC base 22 + (30#13).signExtend 64 = sitePC base 31 := by
    change base + 50#64 + 30#64 = base + 80#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨branch, after⟩ := ready.branchAt (dest := 31) (next := 23) entry .x5 .x19 (available p s)
    (lengthWord p s) 30 haveLeft haveRight rfl dst (by
      change base + 50#64 + 4#64 = base + 54#64
      rw [BitVec.add_assoc]
      rfl)
  have comparison : decide ((available p s).toNat < (lengthWord p s).toNat) = decide (¬Fits p s) := by
    rw [available_nat room]
    congr 1
    apply propext
    change bufferSize p s - headerSize < originSize p s ↔ ¬ (headerSize + originSize p s ≤ bufferSize p s)
    omega
  rw [comparison] at branch after
  refine ⟨subtract.append branch, ?_⟩
  change Cursor p s base (if decide (¬Fits p s) then 31 else 23) (checkedLength p s base) at after
  by_cases fits : Fits p s
  · rw [if_pos fits]
    have no : decide (¬Fits p s) = false := decide_eq_false (fun h => h fits)
    simpa only [no, Bool.false_eq_true, if_false] using after
  · rw [if_neg fits]
    have yes : decide (¬Fits p s) = true := decide_eq_true fits
    simpa only [yes, if_true] using after

def shortReturn (p : Placement) (s : Machine) (base : Address) : Machine :=
  if bufferSize p s < headerSize then checkedHeader p s base else checkedLength p s base

theorem enough_room {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (fits : Fits p s) :
    BodyReplay base (link s) s (capacityTrace p s base) (checkedLength p s base) ∧
      Cursor p s base 23 (checkedLength p s base) := by
  have room : headerSize ≤ bufferSize p s := by have fit : headerSize + originSize p s ≤ bufferSize p s := fits; omega
  obtain ⟨before, c⟩ := test_header entry
  rw [if_neg (Nat.not_lt.mpr room)] at c
  obtain ⟨after, ready⟩ := test_length entry room c
  rw [if_pos fits] at ready
  unfold capacityTrace
  rw [if_neg (Nat.not_lt.mpr room)]
  exact ⟨before.append after, ready⟩

theorem too_short {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (fits : ¬Fits p s) :
    BodyReplay base (link s) s (capacityTrace p s base) (shortReturn p s base) ∧
      Cursor p s base 31 (shortReturn p s base) := by
  obtain ⟨before, c⟩ := test_header entry
  unfold capacityTrace shortReturn
  by_cases shorter : bufferSize p s < headerSize
  · rw [if_pos shorter] at c
    simp only [if_pos shorter, List.append_nil]
    exact ⟨before, c⟩
  · rw [if_neg shorter] at c
    simp only [if_neg shorter]
    obtain ⟨after, ready⟩ := test_length entry (Nat.le_of_not_gt shorter) c
    rw [if_neg fits] at ready
    exact ⟨before.append after, ready⟩

end Discv5.LocalRecord.RISCV64
