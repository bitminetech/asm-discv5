import Proofs.Discv5SessionPutRISCV64ScanFrame

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SessionFind.RISCV64 (executeScalar resultAddress statePointer slotAddress slotData request endpointBytes)
open Discv5.SessionFind (slotCount slotSize sessionsOffset reference)

structure ScanLoop (p : Placement) (initial afterFind : Machine) (base : Address)
    (current : Machine) (index count oldest : Nat) : Prop where
  state : ScanRead p initial afterFind base 26 current
  location : current.regs.get? .x21 = some (slotAddress (table p initial) index)
  oldest : current.regs.get? .x23 = some (slotAddress (table p initial) oldest)
  remaining : current.regs.get? .x22 = some (BitVec.ofNat 64 count)

structure Selected (p : Placement) (initial afterFind : Machine) (base : Address)
    (current : Machine) (index : Nat) : Prop where
  state : ScanRead p initial afterFind base 35 current
  location : current.regs.get? .x21 = some (slotAddress (table p initial) index)

private theorem result_address_hit {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (hit : reference (slotData p s) (request p s) (endpointBytes p s) = some i) :
    resultAddress p s = slotAddress (table p s) i ∧ slotAddress (table p s) i ≠ 0 := by
  have bound := search_bound (slotData p s) (request p s) (endpointBytes p s) slotCount 0 i hit
  refine ⟨?_, slot_nonzero entry i (by omega)⟩
  unfold resultAddress
  rw [hit]
  rfl

private theorem result_address_miss {p : Placement} {s : Machine}
    (miss : reference (slotData p s) (request p s) (endpointBytes p s) = none) :
    resultAddress p s = 0 := by
  unfold resultAddress
  rw [miss]
  rfl

def afterResultMove (p : Placement) (s : Machine) (base : Address) (t : Machine) : Machine :=
  writeAdvance base 18 19 t .x21 (resultAddress p s)

theorem move_result {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (found : Found p s base t) :
    PatchSegment p s base t [observed t (sitePC base 18) (siteAt 18)] (afterResultMove p s base t) ∧
      ScanRead p s t base 19 (afterResultMove p s base t) ∧
      (afterResultMove p s base t).regs.get? .x21 = some (resultAddress p s) := by
  let u := prepared base 18 t
  have value : u.regs.get? .x10 = some (resultAddress p s) :=
    (read_put_other _ _ _ _ (by decide)).trans found.result
  have source : (rX_bits (.Regidx 10)).run u = .ok (resultAddress p s) u := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read u .x10 _ value]
  obtain ⟨path, cursor⟩ := found.cursor.moveAt (j := 19) entry .x21 (resultAddress p s)
    rfl (by decide) (.Regidx 10) (.Regidx 21) (resultAddress p s) source rfl rfl rfl
  exact ⟨path, ⟨cursor, (SelectionFrame.refl t).write .x21 _ (.inr (.inr (.inr (.inl rfl))))⟩,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)⟩

theorem choose_hit {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (found : Found p s base t) {i : Nat}
    (hit : reference (slotData p s) (request p s) (endpointBytes p s) = some i) :
    ∃ u trace, PatchSegment p s base t trace u ∧ trace.length = 2 ∧ GrantedTrace p s base trace ∧ trace = [event base 18, event base 19] ∧ Selected p s t base u i := by
  obtain ⟨start, c, value⟩ := move_result entry found
  let moved := afterResultMove p s base t
  let a := prepared base 19 moved
  obtain ⟨address, nonzero⟩ := result_address_hit entry hit
  have v : a.regs.get? .x21 = some (slotAddress (table p s) i) :=
    (read_put_other _ _ _ _ (by decide)).trans ((congrArg some address) ▸ value)
  have source : (rX_bits (.Regidx 21)).run a = .ok (slotAddress (table p s) i) a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x21 _ v]
  obtain ⟨one, after⟩ := c.cursor.branchAt (j := 35) entry .BNE 56 (.Regidx 21) (.Regidx 0)
    (slotAddress (table p s) i) 0 source rfl rfl (by
      rw [if_pos (show condition .BNE (slotAddress (table p s) i) 0 = true by exact bne_iff_ne.mpr nonzero)]
      exact hit_taken base)
  refine ⟨_, _, start.append one, rfl, (grant_pure entry 18 rfl rfl).append (grant_pure entry 19 rfl rfl), rfl, c.branch after, ?_⟩
  simp (config := {decide := true}) only [jumpTo, read_put_other, value, address]

theorem branch_miss {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (found : Found p s base t)
    (miss : reference (slotData p s) (request p s) (endpointBytes p s) = none) :
    let u := jumpTo (afterResultMove p s base t) (sitePC base 20)
    ∃ trace, PatchSegment p s base t trace u ∧ trace.length = 2 ∧ GrantedTrace p s base trace ∧ trace = [event base 18, event base 19] ∧ ScanRead p s t base 20 u := by
  intro u
  obtain ⟨start, c, value⟩ := move_result entry found
  let moved := afterResultMove p s base t
  let a := prepared base 19 moved
  have v : a.regs.get? .x21 = some 0 :=
    (read_put_other _ _ _ _ (by decide)).trans ((congrArg some (result_address_miss miss)) ▸ value)
  have source : (rX_bits (.Regidx 21)).run a = .ok 0 a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x21 _ v]
  obtain ⟨one, next⟩ := c.cursor.branchAt (j := 20) entry .BNE 56 (.Regidx 21) (.Regidx 0) 0 0
    source rfl rfl (by
      change fall base 19 = sitePC base 20
      exact fall_site rfl)
  exact ⟨_, start.append one, rfl, (grant_pure entry 18 rfl rfl).append (grant_pure entry 19 rfl rfl), rfl, c.branch next⟩

end Discv5.SessionPut.RISCV64
