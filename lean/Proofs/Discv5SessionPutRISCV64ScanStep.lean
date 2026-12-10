import Proofs.Discv5SessionPutRISCV64ScanStart

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SessionFind.RISCV64 (executeScalar statePointer slotAddress slotData request endpointBytes volatile)
open Discv5.SessionFind (slotCount slotSize reference)

theorem ScanRead.loadMarker {p : Placement} {s t u : Machine} {base : Address} {i j : Index}
    (entry : Entry p s base) (found : Found p s base t) (read : ScanRead p s t base i u)
    (index : Nat) (fits : index < slotCount) (src dst : regidx)
    (reg : Register) (word : RegisterType reg) (volatileReg : volatile reg = true) (notNext : reg ≠ .nextPC)
    (affects : reg = .x5 ∨ reg = .x6 ∨ reg = .x17 ∨ reg = .x21 ∨ reg = .x22 ∨ reg = .x23)
    (regRead : (rX_bits src).run (prepared base i u) = .ok (slotAddress (table p s) index) (prepared base i u))
    (regWrite : (wX_bits dst (slotData p s index).marker).run (prepared base i u) =
      .ok () (put (prepared base i u) reg word))
    (opcode : (siteAt i).scalar = .LOAD (64, src, dst, false, 8))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    PatchSegment p s base u [observed u (sitePC base i) (siteAt i)] (writeAdvance base i j u reg word) ∧
      ScanRead p s t base j (writeAdvance base i j u reg word) := by
  have span := table_field entry fits (offset := 64) (width := 8) (by decide)
  have aligned := table_word_aligned entry index fits (offset := 64) (by decide) (by decide)
  have same := scan_word found read span
  obtain ⟨run, next⟩ := read.cursor.loadAt entry reg word volatileReg notNext src dst 64 regRead
    (fun q hq => .inr (.inl (span q hq))) aligned
    (by
      change (wX_bits dst (mappedBytes (view p (prepared base i u))
        (slotAddress (table p s) index + 64#64) 8)).run (prepared base i u) = _
      rw [same]
      exact regWrite) opcode successor
  exact ⟨run, read.write reg word affects next⟩

def afterMarker (p : Placement) (s : Machine) (base : Address) (u : Machine) (i : Nat) : Machine :=
  writeAdvance base 26 27 u .x5 (slotData p s i).marker

theorem load_current_marker {p : Placement} {s t u : Machine} {base : Address} {i n best : Nat}
    (entry : Entry p s base) (found : Found p s base t) (loop : ScanLoop p s t base u i n best)
    (inRange : i < slotCount) :
    PatchSegment p s base u [observed u (sitePC base 26) (siteAt 26)] (afterMarker p s base u i) ∧
      ScanRead p s t base 27 (afterMarker p s base u i) := by
  let f := prepared base 26 u
  have reg : f.regs.get? .x21 = some (slotAddress (table p s) i) :=
    (read_put_other _ _ _ _ (by decide)).trans loop.location
  have read : (rX_bits (.Regidx 21)).run f = .ok (slotAddress (table p s) i) f := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read f .x21 _ reg]
  exact loop.state.loadMarker (j := 27) entry found i inRange (.Regidx 21) (.Regidx 5) .x5
    (slotData p s i).marker rfl (by decide) (.inl rfl) read rfl rfl rfl

def markerTrace (base addr : Address) : List Access :=
  [event base 26 (addr + 64#64), event base 27]

theorem branch_current_marker {p : Placement} {s t u : Machine} {base : Address} {i n best : Nat}
    (entry : Entry p s base) (found : Found p s base t) (loop : ScanLoop p s t base u i n best)
    (inRange : i < slotCount) :
    let j : Index := if (slotData p s i).marker = 0 then 35 else 28
    let v := jumpTo (afterMarker p s base u i) (sitePC base j)
    ∃ events, PatchSegment p s base u events v ∧ events.length = 2 ∧ GrantedTrace p s base events ∧
      events = markerTrace base (slotAddress (table p s) i) ∧ ScanRead p s t base j v ∧
      v.regs.get? .x21 = some (slotAddress (table p s) i) ∧
      v.regs.get? .x23 = some (slotAddress (table p s) best) ∧
      v.regs.get? .x22 = some (BitVec.ofNat 64 n) ∧
      v.regs.get? .x5 = some (slotData p s i).marker := by
  intro j v
  obtain ⟨load, next⟩ := load_current_marker entry found loop inRange
  let temp := afterMarker p s base u i
  let f := prepared base 27 temp
  have reg : f.regs.get? .x5 = some (slotData p s i).marker := by
    simp (config := {decide := true}) only [f, temp, afterMarker, prepared, writeAdvance, read_put_other, read_put]
  have read : (rX_bits (.Regidx 5)).run f = .ok (slotData p s i).marker f := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read f .x5 _ reg]
  have edge : if condition .BEQ (slotData p s i).marker 0 then
      sitePC base 27 + (26#13).signExtend 64 = sitePC base j else fall base 27 = sitePC base j := by
    by_cases mark : (slotData p s i).marker = 0
    · rw [if_pos (show condition .BEQ (slotData p s i).marker 0 = true from beq_iff_eq.mpr mark)]
      unfold j
      rw [if_pos mark]
      exact empty_slot_taken base
    · rw [if_neg (show ¬ condition .BEQ (slotData p s i).marker 0 = true from fun hit => mark (beq_iff_eq.mp hit))]
      unfold j
      rw [if_neg mark]
      exact fall_site rfl
  obtain ⟨branch, nextCursor⟩ := next.cursor.branchAt (j := j) entry .BEQ 26 (.Regidx 5) (.Regidx 0)
    (slotData p s i).marker 0 read rfl rfl edge
  have grant : GrantedTrace p s base [observed u (sitePC base 26) (siteAt 26)] :=
    grant_read entry 26 (slotAddress (table p s) i + 64#64) 8 (by
      change some ((u.regs.get? .x21).getD 0 + 64#64, 8) = _
      rw [loop.location]; rfl) rfl
      (fun j hj => .inr (.inl (table_field entry inRange (offset := 64) (width := 8) (by decide) j hj)))
  refine ⟨_, load.append branch, rfl, grant.append (grant_pure entry 27 rfl rfl), ?_, next.branch nextCursor, ?_, ?_, ?_, ?_⟩
  · have eq := observed_of_address (u := u) (base := base) (i := 26) (addr := slotAddress (table p s) i + 64#64) (by
      change (u.regs.get? .x21).getD 0 + 64#64 = _
      rw [loop.location]; rfl)
    rw [eq]
    rfl
  all_goals
    simp (config := {decide := true}) only [v, jumpTo, afterMarker, writeAdvance, prepared,
      read_put_other, read_put, loop.location, loop.oldest, loop.remaining]

def oldestAfter (p : Placement) (s : Machine) (i best : Nat) : Nat :=
  if (slotData p s i).marker.toNat < (slotData p s best).marker.toNat then i else best

structure NonemptyScan (p : Placement) (s t : Machine) (base : Address) (u : Machine)
    (i n best : Nat) : Prop where
  read : ScanRead p s t base 28 u
  location : u.regs.get? .x21 = some (slotAddress (table p s) i)
  oldest : u.regs.get? .x23 = some (slotAddress (table p s) best)
  remaining : u.regs.get? .x22 = some (BitVec.ofNat 64 n)
  marker : u.regs.get? .x5 = some (slotData p s i).marker

def oldestTrace (base addr : Address) (updated : Bool) : List Access :=
  [event base 28 (addr + 64#64), event base 29] ++ if updated then [event base 30] else []

theorem compare_oldest {p : Placement} {s t u : Machine} {base : Address} {i n best : Nat}
    (entry : Entry p s base) (found : Found p s base t) (loop : NonemptyScan p s t base u i n best)
    (validBest : best < slotCount) :
    ∃ v events, PatchSegment p s base u events v ∧ events.length ≤ 3 ∧ GrantedTrace p s base events ∧
      events = oldestTrace base (slotAddress (table p s) best)
        (decide ((slotData p s i).marker.toNat < (slotData p s best).marker.toNat)) ∧
      ScanRead p s t base 31 v ∧
      v.regs.get? .x21 = some (slotAddress (table p s) i) ∧
      v.regs.get? .x23 = some (slotAddress (table p s) (oldestAfter p s i best)) ∧
      v.regs.get? .x22 = some (BitVec.ofNat 64 n) := by
  let a := prepared base 28 u
  have bestReg : a.regs.get? .x23 = some (slotAddress (table p s) best) :=
    (read_put_other _ _ _ _ (by decide)).trans loop.oldest
  have source : (rX_bits (.Regidx 23)).run a = .ok (slotAddress (table p s) best) a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x23 _ bestReg]
  obtain ⟨load, c⟩ := loop.read.loadMarker (j := 29) entry found best validBest (.Regidx 23)
    (.Regidx 6) .x6 (slotData p s best).marker rfl (by decide) (.inr (.inl rfl)) source rfl rfl rfl
  let b := writeAdvance base 28 29 u .x6 (slotData p s best).marker
  let f := prepared base 29 b
  have x5 : f.regs.get? .x5 = some (slotData p s i).marker := by
    simp (config := {decide := true}) only [f, b, writeAdvance, prepared, read_put_other, loop.marker]
  have x6 : f.regs.get? .x6 = some (slotData p s best).marker := by
    simp (config := {decide := true}) only [f, b, writeAdvance, prepared, read_put_other, read_put]
  have left : (rX_bits (.Regidx 5)).run f = .ok (slotData p s i).marker f := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read f .x5 _ x5]
  have right : (rX_bits (.Regidx 6)).run f = .ok (slotData p s best).marker f := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read f .x6 _ x6]
  have grant : GrantedTrace p s base [observed u (sitePC base 28) (siteAt 28)] :=
    grant_read entry 28 (slotAddress (table p s) best + 64#64) 8 (by
      change some ((u.regs.get? .x23).getD 0 + 64#64, 8) = _
      rw [loop.oldest]; rfl) rfl
      (fun j hj => .inr (.inl (table_field entry validBest (offset := 64) (width := 8) (by decide) j hj)))
  have access := observed_of_address (u := u) (base := base) (i := 28) (addr := slotAddress (table p s) best + 64#64) (by
    change (u.regs.get? .x23).getD 0 + 64#64 = _
    rw [loop.oldest]; rfl)
  by_cases newer : (slotData p s i).marker.toNat < (slotData p s best).marker.toNat
  · have edge : condition .BGEU (slotData p s i).marker (slotData p s best).marker = false := by
      rw [unsigned_ge, decide_eq_false_iff_not]
      omega
    obtain ⟨branch, j⟩ := c.cursor.branchAt (j := 30) entry .BGEU 6 (.Regidx 5) (.Regidx 6)
      (slotData p s i).marker (slotData p s best).marker left right rfl
      (by rw [if_neg (by rw [edge]; decide)]; exact fall_site rfl)
    let m := jumpTo b (sitePC base 30)
    let g := prepared base 30 m
    have pos : g.regs.get? .x21 = some (slotAddress (table p s) i) := by
      simp (config := {decide := true}) only [g, m, jumpTo, b, writeAdvance, prepared, read_put_other, loop.location]
    have value : (rX_bits (.Regidx 21)).run g = .ok (slotAddress (table p s) i) g := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read g .x21 _ pos]
    obtain ⟨move, endCursor⟩ := j.moveAt (j := 31) entry .x23 (slotAddress (table p s) i) rfl (by decide)
      (.Regidx 21) (.Regidx 23) (slotAddress (table p s) i) value rfl rfl rfl
    have result := (c.branch j).write .x23 (slotAddress (table p s) i)
      (.inr (.inr (.inr (.inr (.inr rfl))))) endCursor
    refine ⟨_, _, load.append (branch.append move), by simp, grant.append ((grant_pure entry 29 rfl rfl).append (grant_pure entry 30 rfl rfl)), ?_, result, ?_, ?_, ?_⟩
    · rw [access]
      simp only [oldestTrace, newer, decide_true, if_true]
      rfl
    all_goals
      simp (config := {decide := true}) only [jumpTo, writeAdvance, prepared, read_put_other,
        read_put, loop.location, loop.remaining, oldestAfter, if_pos newer]
  · have edge : condition .BGEU (slotData p s i).marker (slotData p s best).marker = true := by
      rw [unsigned_ge, decide_eq_true_eq]
      omega
    obtain ⟨branch, j⟩ := c.cursor.branchAt (j := 31) entry .BGEU 6 (.Regidx 5) (.Regidx 6)
      (slotData p s i).marker (slotData p s best).marker left right rfl (by
        rw [if_pos edge]
        change base + 78#64 + 6#64 = base + 84#64
        rw [BitVec.add_assoc]; rfl)
    refine ⟨_, _, load.append branch, by simp, grant.append (grant_pure entry 29 rfl rfl), ?_, c.branch j, ?_, ?_, ?_⟩
    · rw [access]
      simp only [oldestTrace, newer, decide_false]
      rfl
    all_goals
      simp (config := {decide := true}) only [jumpTo, writeAdvance, prepared, read_put_other,
        loop.location, loop.oldest, loop.remaining, oldestAfter, if_neg newer]

end Discv5.SessionPut.RISCV64
