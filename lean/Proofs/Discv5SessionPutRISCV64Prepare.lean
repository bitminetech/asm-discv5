import Proofs.Discv5SessionPutRISCV64Scalar
import Proofs.Discv5SessionPutRISCV64Spills

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

def args1 (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 12 13 (spillState p s base 11) .x26 (scratch s)

def args2 (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 13 14 (args1 p s base) .x9 (needle s)

def args3 (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 14 15 (args2 p s base) .x18 (endpoint s)

def args4 (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 15 16 (args3 p s base) .x19 (writeKey s)

def args5 (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 16 17 (args4 p s base) .x20 (readKey s)

abbrev preparedArguments := args5

theorem prepared_saved_pair (p : Placement) (s : Machine) (base : Address) (r : Register)
    (h : r = .x24 ∨ r = .x25) : (preparedArguments p s base).regs.get? r = s.regs.get? r := by
  rcases h with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [preparedArguments, args5, args4, args3, args2, args1,
      prepared, writeAdvance, read_put_other]
    exact spill_register 11 _ (by decide)

structure Prepared (p : Placement) (s : Machine) (base : Address) (t : Machine) : Prop where
  cursor : Cursor p s base 17 t
  stack : t.regs.get? .x2 = some (localStack s).base
  scratch : t.regs.get? .x10 = some (RISCV64.scratch s)
  needle : t.regs.get? .x11 = some (RISCV64.needle s)
  endpoint : t.regs.get? .x12 = some (RISCV64.endpoint s)
  savedScratch : t.regs.get? .x26 = some (RISCV64.scratch s)
  savedNeedle : t.regs.get? .x9 = some (RISCV64.needle s)
  savedEndpoint : t.regs.get? .x18 = some (RISCV64.endpoint s)
  savedWrite : t.regs.get? .x19 = some (writeKey s)
  savedRead : t.regs.get? .x20 = some (readKey s)
  memory : t.mem = (spillState p s base 11).mem

def prepareTrace (s : Machine) (base : Address) : List Access :=
  allocateTrace s base 11 (by decide) ++ [event base 12, event base 13, event base 14, event base 15, event base 16]

theorem prepare {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    PatchSegment p s base s (prepareTrace s base) (preparedArguments p s base) ∧
      (prepareTrace s base).length = 17 ∧ GrantedTrace p s base (prepareTrace s base) ∧ Prepared p s base (preparedArguments p s base) := by
  obtain ⟨run, count, grants⟩ := spill_run entry 11 (by decide)
  have c0 := spill_cursor entry 11 (by decide)
  let u0 := prepared base 12 (spillState p s base 11)
  have x0 : u0.regs.get? .x10 = some (scratch s) := by
    simp (config := {decide := true}) only [u0, prepared, read_put_other]
    rw [spill_register 11 .x10 (by decide)]
    exact entry.scratchReg
  have r0 : (rX_bits (.Regidx 10)).run u0 = .ok (scratch s) u0 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u0 .x10 _ x0]
  obtain ⟨s0, c1⟩ := c0.moveAt (j := 13) entry .x26 (scratch s) rfl (by decide)
    (.Regidx 10) (.Regidx 26) (scratch s) r0 rfl rfl rfl
  let u1 := prepared base 13 (args1 p s base)
  have x1 : u1.regs.get? .x11 = some (needle s) := by
    simp (config := {decide := true}) only [u1, prepared, args1, writeAdvance, read_put_other]
    rw [spill_register 11 .x11 (by decide)]
    exact entry.needleReg
  have r1 : (rX_bits (.Regidx 11)).run u1 = .ok (needle s) u1 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u1 .x11 _ x1]
  obtain ⟨s1, c2⟩ := c1.moveAt (j := 14) entry .x9 (needle s) rfl (by decide)
    (.Regidx 11) (.Regidx 9) (needle s) r1 rfl rfl rfl
  let u2 := prepared base 14 (args2 p s base)
  have x2 : u2.regs.get? .x12 = some (endpoint s) := by
    simp (config := {decide := true}) only [u2, prepared, args2, args1, writeAdvance, read_put_other]
    rw [spill_register 11 .x12 (by decide)]
    exact entry.endpointReg
  have r2 : (rX_bits (.Regidx 12)).run u2 = .ok (endpoint s) u2 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u2 .x12 _ x2]
  obtain ⟨s2, c3⟩ := c2.moveAt (j := 15) entry .x18 (endpoint s) rfl (by decide)
    (.Regidx 12) (.Regidx 18) (endpoint s) r2 rfl rfl rfl
  let u3 := prepared base 15 (args3 p s base)
  have x3 : u3.regs.get? .x13 = some (writeKey s) := by
    simp (config := {decide := true}) only [u3, prepared, args3, args2, args1, writeAdvance, read_put_other]
    rw [spill_register 11 .x13 (by decide)]
    exact entry.writeKeyReg
  have r3 : (rX_bits (.Regidx 13)).run u3 = .ok (writeKey s) u3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u3 .x13 _ x3]
  obtain ⟨s3, c4⟩ := c3.moveAt (j := 16) entry .x19 (writeKey s) rfl (by decide)
    (.Regidx 13) (.Regidx 19) (writeKey s) r3 rfl rfl rfl
  let u4 := prepared base 16 (args4 p s base)
  have x4 : u4.regs.get? .x14 = some (readKey s) := by
    simp (config := {decide := true}) only [u4, prepared, args4, args3, args2, args1, writeAdvance, read_put_other]
    rw [spill_register 11 .x14 (by decide)]
    exact entry.readKeyReg
  have r4 : (rX_bits (.Regidx 14)).run u4 = .ok (readKey s) u4 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u4 .x14 _ x4]
  obtain ⟨s4, c5⟩ := c4.moveAt (j := 17) entry .x20 (readKey s) rfl (by decide)
    (.Regidx 14) (.Regidx 20) (readKey s) r4 rfl rfl rfl
  refine ⟨run.append (s0.append (s1.append (s2.append (s3.append s4)))), ?_,
    ?_, c5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [prepareTrace, count]
  · exact grants.append ((grant_pure (u := s) entry 12 rfl rfl).append ((grant_pure (u := s) entry 13 rfl rfl).append
      ((grant_pure (u := s) entry 14 rfl rfl).append ((grant_pure (u := s) entry 15 rfl rfl).append (grant_pure (u := s) entry 16 rfl rfl)))))
  · simp (config := {decide := true}) only [preparedArguments, args5, args4, args3, args2, args1,
      writeAdvance, prepared, read_put_other, spill_sp]
  · rw [show (preparedArguments p s base).regs.get? .x10 = (spillState p s base 11).regs.get? .x10 by
      simp (config := {decide := true}) only [preparedArguments, args5, args4, args3, args2, args1,
        writeAdvance, prepared, read_put_other]]
    exact (spill_register 11 .x10 (by decide)).trans entry.scratchReg
  · rw [show (preparedArguments p s base).regs.get? .x11 = (spillState p s base 11).regs.get? .x11 by
      simp (config := {decide := true}) only [preparedArguments, args5, args4, args3, args2, args1,
        writeAdvance, prepared, read_put_other]]
    exact (spill_register 11 .x11 (by decide)).trans entry.needleReg
  · rw [show (preparedArguments p s base).regs.get? .x12 = (spillState p s base 11).regs.get? .x12 by
      simp (config := {decide := true}) only [preparedArguments, args5, args4, args3, args2, args1,
        writeAdvance, prepared, read_put_other]]
    exact (spill_register 11 .x12 (by decide)).trans entry.endpointReg
  all_goals simp (config := {decide := true}) only [preparedArguments, args5, args4, args3, args2, args1,
    writeAdvance, prepared, read_put_other, read_put]

end Discv5.SessionPut.RISCV64
