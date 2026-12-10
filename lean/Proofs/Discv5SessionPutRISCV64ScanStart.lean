import Proofs.Discv5SessionPutRISCV64Choose

namespace Discv5.SessionPut.RISCV64
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SessionFind.RISCV64 (executeScalar resultAddress statePointer slotAddress slotData request endpointBytes)
open Discv5.SessionFind (slotCount slotSize sessionsOffset reference)

private theorem context_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (scratch s + 8#64).toNat % 8 = 0 := by
  have v := entry.contextValid
  rw [BitVec.toNat_add_of_lt (by change (scratch s).toNat + 8 < 2^64; omega)]
  change ((scratch s).toNat + 8) % 8 = 0
  have a := entry.scratchAligned
  omega

def scanStartTrace (s : Machine) (base : Address) : List Access :=
  [event base 18, event base 19, event base 20 (scratch s + 8#64), event base 21,
    event base 22, event base 23, event base 24, event base 25]

theorem start_scan {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (found : Found p s base t)
    (miss : reference (slotData p s) (request p s) (endpointBytes p s) = none) :
    ∃ cur trace, PatchSegment p s base t trace cur ∧ trace.length = 8 ∧ GrantedTrace p s base trace ∧ trace = scanStartTrace s base ∧
      ScanLoop p s t base cur 0 slotCount 0 := by
  obtain ⟨start, path, count, startGrant, startEq, read⟩ := branch_miss entry found miss
  let c0 := jumpTo (afterResultMove p s base t) (sitePC base 20)
  let u0 := prepared base 20 c0
  have scratchReg : u0.regs.get? .x26 = some (scratch s) := by
    exact (read_put_other _ _ _ _ (by decide)).trans
      ((read.quiet.kept .x26 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans found.scratch)
  have scratchRead : (rX_bits (.Regidx 26)).run u0 = .ok (scratch s) u0 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u0 .x26 _ scratchReg]
  have context : mappedBytes (view p u0) (scratch s + 8#64) 8 = statePointer p s := by
    refine ((read.quiet.put .nextPC _ (.inr (.inl rfl))).read_word _).trans ?_
    exact Discv5.SessionFind.RISCV64.mappedBytes_equal _ _ _ _
      (fun j hj => found.data _ (.inr (.inl (context_span entry j hj))))
  obtain ⟨a0, c1⟩ := read.cursor.loadAt (j := 21) entry .x5 (statePointer p s) rfl (by decide)
    (.Regidx 26) (.Regidx 5) 8 scratchRead
    (fun j hj => .inl (.inl (context_span entry j hj))) (context_aligned entry)
    (by change (wX_bits (.Regidx 5) (mappedBytes (view p u0) (scratch s + 8#64) 8)).run u0 = _
        rw [context]; rfl) rfl rfl
  let c1s := writeAdvance base 20 21 c0 .x5 (statePointer p s)
  have q1 := read.write .x5 (statePointer p s) (.inl rfl) c1
  have li : (executeScalar (siteAt 21).scalar).run (prepared base 21 c1s) =
      .ok (.Retire_Success ()) (put (prepared base 21 c1s) .x17 0x31000#64) := rfl
  obtain ⟨a1, c2⟩ := c1.writeAt (j := 22) entry .x17 0x31000#64 rfl (by decide) li (commuting_upper 49 (.Regidx 17) .LUI) rfl
  let c2s := writeAdvance base 21 22 c1s .x17 0x31000#64
  let u2 := prepared base 22 c2s
  have q2 := q1.write .x17 0x31000#64 (.inr (.inr (.inl rfl))) c2
  have up : u2.regs.get? .x17 = some 0x31000#64 := by
    simp (config := {decide := true}) only [u2, c2s, prepared, writeAdvance, read_put_other, read_put]
  have upRead : (rX_bits (.Regidx 17)).run u2 = .ok 0x31000#64 u2 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u2 .x17 _ up]
  obtain ⟨a2, c3⟩ := c2.addAt (j := 23) entry .x17 0x30db0#64 rfl (by decide)
    (.Regidx 17) (.Regidx 17) 0x31000#64 (-592) upRead rfl rfl rfl
  let c3s := writeAdvance base 22 23 c2s .x17 0x30db0#64
  let u3 := prepared base 23 c3s
  have q3 := q2.write .x17 0x30db0#64 (.inr (.inr (.inl rfl))) c3
  have upper : u3.regs.get? .x17 = some 0x30db0#64 := by
    simp (config := {decide := true}) only [u3, c3s, prepared, writeAdvance, read_put_other, read_put]
  have state : u3.regs.get? .x5 = some (statePointer p s) := by
    simp (config := {decide := true}) only
      [u3, c3s, c2s, c1s, prepared, writeAdvance, read_put_other, read_put]
  have upperRead : (rX_bits (.Regidx 17)).run u3 = .ok 0x30db0#64 u3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u3 .x17 _ upper]
  have stateRead : (rX_bits (.Regidx 5)).run u3 = .ok (statePointer p s) u3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u3 .x5 _ state]
  obtain ⟨a3, c4⟩ := c3.sumAt (j := 24) entry .x21 (table p s) rfl (by decide)
    (.Regidx 5) (.Regidx 17) (.Regidx 21) (statePointer p s) 0x30db0#64 stateRead upperRead rfl rfl rfl
  let c4s := writeAdvance base 23 24 c3s .x21 (table p s)
  let u4 := prepared base 24 c4s
  have q4 := q3.write .x21 (table p s) (.inr (.inr (.inr (.inl rfl)))) c4
  have tableReg : u4.regs.get? .x21 = some (table p s) := by
    simp (config := {decide := true}) only [u4, c4s, prepared, writeAdvance, read_put_other, read_put]
  have tableRead : (rX_bits (.Regidx 21)).run u4 = .ok (table p s) u4 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u4 .x21 _ tableReg]
  obtain ⟨a4, c5⟩ := c4.moveAt (j := 25) entry .x23 (table p s) rfl (by decide)
    (.Regidx 21) (.Regidx 23) (table p s) tableRead rfl rfl rfl
  have q5 := q4.write .x23 (table p s) (.inr (.inr (.inr (.inr (.inr rfl))))) c5
  obtain ⟨a5, c6⟩ := c5.addAt (j := 26) entry .x22 256#64 rfl (by decide)
    (.Regidx 0) (.Regidx 22) 0 256 rfl rfl rfl rfl
  have q6 := q5.write .x22 256#64 (.inr (.inr (.inr (.inr (.inl rfl))))) c6
  have raw : c0.regs.get? .x26 = some (scratch s) :=
    (read.quiet.kept .x26 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans found.scratch
  have access : observed c0 (sitePC base 20) (siteAt 20) = event base 20 (scratch s + 8#64) := by
    apply observed_of_address
    change (c0.regs.get? .x26).getD 0 + 8#64 = _
    rw [raw]; rfl
  refine ⟨_, _, path.append (a0.append (a1.append (a2.append (a3.append (a4.append a5))))),
    by simp [count], ?_, ?_, q6, ?_, ?_, ?_⟩
  · have grant : GrantedTrace p s base [observed c0 (sitePC base 20) (siteAt 20)] :=
      grant_read entry 20 (scratch s + 8#64) 8 (by
        change some ((c0.regs.get? .x26).getD 0 + 8#64, 8) = _
        rw [raw]; rfl) rfl (fun j hj => .inl (.inl (context_span entry j hj)))
    exact startGrant.append (grant.append ((grant_pure entry 21 rfl rfl).append
      ((grant_pure entry 22 rfl rfl).append ((grant_pure entry 23 rfl rfl).append
        ((grant_pure entry 24 rfl rfl).append (grant_pure entry 25 rfl rfl))))))
  · rw [startEq, access]
    rfl
  · simp (config := {decide := true}) only [writeAdvance, prepared, read_put_other, read_put]
    change some (table p s) = some (table p s + 0#64)
    rw [BitVec.add_zero]
  · simp (config := {decide := true}) only [writeAdvance, prepared, read_put_other, read_put]
    change some (table p s) = some (table p s + 0#64)
    rw [BitVec.add_zero]
  · simp (config := {decide := true}) only [writeAdvance, prepared, read_put_other, read_put]

end Discv5.SessionPut.RISCV64
