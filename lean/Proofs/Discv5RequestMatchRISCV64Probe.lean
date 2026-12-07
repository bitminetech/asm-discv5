import Proofs.Discv5RequestMatchRISCV64Guard
import Proofs.Discv5RequestMatchRISCV64Call

namespace Discv5.RequestMatch.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def nodeTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) : List Access :=
  [event base 29, event base 30, event base 31, event base 32] ++
    compareEvents base (compareAddress p s index false) (compareQuery s false) ++ [event base 33]

def endpointTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) : List Access :=
  [event base 34, event base 35, event base 36, event base 37] ++
    compareEvents base (compareAddress p s index true) (compareQuery s true) ++ [event base 38]

def probeTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) : List Access :=
  guardTrace p s base index ++
    if eligible p s index then
      nodeTrace p s base index ++
        if idMatch (query p s) (slotData p s index) then endpointTrace p s base index else []
    else []

private theorem equal_or_zero (a b : Nat → BitVec 8) :
    ((Discv5.Reference.byteEqual a b 32 == 0#64) == true) =
      !(Discv5.Reference.byteEqual a b 32 == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

private theorem node_check {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState p initial base 29 s index count) :
    ∃ t, Replay base (link initial) s (nodeTrace p initial base index) t ∧
      LoopState p initial base (if idMatch (query p initial) (slotData p initial index) then 34 else 41) t index count := by
  let slot := slotAddress (table p initial) index
  have known : Gpr.read (prepared base 29 s) .x20 = some slot :=
    (read_put_other _ _ _ _ (by decide)).trans ready.slot
  obtain ⟨h29, c30⟩ := ready.cursor.sumAt (j := 30) entry .x10 .zero .x20 0 slot rfl known rfl rfl
  have k30 := ready.transferScratch .x10 _ (.inr (.inl rfl)) c30
  obtain ⟨h30, c31⟩ := c30.sumAt (j := 31) entry .x11 .zero .x9 0 (nodeId initial) rfl
    ((read_put_other _ _ _ _ (by decide)).trans k30.needle) rfl rfl
  have k31 := k30.transferScratch .x11 _ (.inr (.inr (.inl rfl))) c31
  obtain ⟨h31, c32⟩ := c31.addAt (j := 32) entry .x12 .zero 0 32 rfl rfl rfl
  have k32 := k31.transferScratch .x12 _ (.inr (.inr (.inr rfl))) c32
  obtain ⟨u, ran, c33, result, held⟩ := invoke_compare callee entry false c32 index listed
    (by simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
        change some (0#64 + slot) = some (slot + 0#64)
        rw [BitVec.zero_add, BitVec.add_zero])
    (by simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
        change some (0#64 + nodeId initial) = some (nodeId initial)
        rw [BitVec.zero_add])
    (by simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put])
  have still := k32.transfer c33 (by
    intro r allowed
    rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl <;> exact held _ rfl (by decide))
  let v := Discv5.Reference.byteEqual (slotData p initial index).nodeId (query p initial).nodeId 32
  have test : ((v == 0#64) == true) = !(idMatch (query p initial) (slotData p initial index)) := equal_or_zero _ _
  have read : Gpr.read (prepared base 33 u) .x10 = some v := (read_put_other _ _ _ _ (by decide)).trans result
  have first := (h29.append (h30.append h31)).raw.append ran
  cases found : idMatch (query p initial) (slotData p initial index)
  · obtain ⟨last, c41⟩ := c33.branchAt (j := 41) entry .x10 .zero v 0 true true 24 read rfl rfl
      (test.trans (congrArg Bool.not found)) rfl
    exact ⟨_, first.append last.raw, still.transferJump c41⟩
  · obtain ⟨last, c34⟩ := c33.branchAt (j := 34) entry .x10 .zero v 0 true false 24 read rfl rfl
      (test.trans (congrArg Bool.not found)) rfl
    exact ⟨_, first.append last.raw, still.transferJump c34⟩

private theorem endpoint_check {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState p initial base 34 s index count) :
    ∃ t, Replay base (link initial) s (endpointTrace p initial base index ++
      if endpointMatch (query p initial) (slotData p initial index) then [event base 39, event base 40] else []) t ∧
      (if endpointMatch (query p initial) (slotData p initial index) then
        Cursor p initial base 45 t ∧ t.regs.get? .x10 = some (slotAddress (table p initial) index)
       else LoopState p initial base 41 t index count) := by
  let slot := slotAddress (table p initial) index
  have known : Gpr.read (prepared base 34 s) .x20 = some slot :=
    (read_put_other _ _ _ _ (by decide)).trans ready.slot
  obtain ⟨h34, c35⟩ := ready.cursor.addAt (j := 35) entry .x10 .x20 slot 72 known rfl rfl
  have k35 := ready.transferScratch .x10 _ (.inr (.inl rfl)) c35
  obtain ⟨h35, c36⟩ := c35.addAt (j := 36) entry .x11 .x26 (scratch initial) 32
    ((read_put_other _ _ _ _ (by decide)).trans k35.scratch) rfl rfl
  have k36 := k35.transferScratch .x11 _ (.inr (.inr (.inl rfl))) c36
  obtain ⟨h36, c37⟩ := c36.addAt (j := 37) entry .x12 .zero 0 32 rfl rfl rfl
  have k37 := k36.transferScratch .x12 _ (.inr (.inr (.inr rfl))) c37
  obtain ⟨u, ran, c38, result, held⟩ := invoke_compare callee entry true c37 index listed
    (by simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]; rfl)
    (by simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]; rfl)
    (by simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put])
  have still := k37.transfer c38 (by
    intro r allowed
    rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl <;> exact held _ rfl (by decide))
  let v := Discv5.Reference.byteEqual (slotData p initial index).endpoint (query p initial).endpoint 32
  have test : ((v == 0#64) == true) = !(endpointMatch (query p initial) (slotData p initial index)) := equal_or_zero _ _
  have read : Gpr.read (prepared base 38 u) .x10 = some v := (read_put_other _ _ _ _ (by decide)).trans result
  have first := (h34.append (h35.append h36)).raw.append ran
  cases found : endpointMatch (query p initial) (slotData p initial index)
  · obtain ⟨last, c41⟩ := c38.branchAt (j := 41) entry .x10 .zero v 0 true true 6 read rfl rfl
      (test.trans (congrArg Bool.not found)) rfl
    refine ⟨jumpTo u (sitePC base 41), ?_, still.transferJump c41⟩
    simpa only [endpointTrace, callSite, Bool.true_eq, if_true, Bool.false_eq_true, if_false,
      List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using first.append last.raw
  · obtain ⟨h38, c39⟩ := c38.branchAt (j := 39) entry .x10 .zero v 0 true false 6 read rfl rfl
      (test.trans (congrArg Bool.not found)) rfl
    have k39 := still.transferJump c39
    obtain ⟨h39, c40⟩ := c39.sumAt (j := 40) entry .x10 .zero .x20 0 slot rfl
      ((read_put_other _ _ _ _ (by decide)).trans k39.slot) rfl rfl
    obtain ⟨h40, c45⟩ := c40.jumpAt (j := 45) entry 14 rfl rfl
    let picked := writeAdvance base 39 (jumpTo u (sitePC base 39)) .x10 (0#64 + slot) (sitePC base 40)
    refine ⟨jumpTo picked (sitePC base 45), ?_, c45, ?_⟩
    · simpa only [endpointTrace, callSite, if_pos rfl, List.append_assoc, List.cons_append,
        List.nil_append] using first.append (h38.append (h39.append h40)).raw
    · simp (config := {decide := true}) only [jumpTo, picked, writeAdvance, Gpr.write, read_put_other,
        read_put, BitVec.zero_add, slot]

theorem qualifying (p : Placement) (s : Machine) (index : Nat) : qualifies (query p s) (slotData p s index) =
    (eligible p s index && idMatch (query p s) (slotData p s index) && endpointMatch (query p s) (slotData p s index)) := rfl

theorem probe {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState p initial base 23 s index count) :
    ∃ t, Replay base (link initial) s
      (probeTrace p initial base index ++
        if qualifies (query p initial) (slotData p initial index) then [event base 39, event base 40] else []) t ∧
      (if qualifies (query p initial) (slotData p initial index) then
        Cursor p initial base 45 t ∧ t.regs.get? .x10 = some (slotAddress (table p initial) index)
       else LoopState p initial base 41 t index count) := by
  obtain ⟨first, guards, prepared⟩ := guard_slots entry listed ready
  cases gate : eligible p initial index
  · have reject : qualifies (query p initial) (slotData p initial index) = false := by rw [qualifying, gate]; rfl
    simp only [gate, Bool.false_eq_true, if_false] at prepared
    exact ⟨first, by simpa only [probeTrace, gate, reject, Bool.false_eq_true, if_false, List.append_nil] using guards,
      by simpa only [reject, Bool.false_eq_true, if_false] using prepared⟩
  · simp only [gate, if_pos rfl] at prepared
    obtain ⟨second, ids, after⟩ := node_check callee entry listed prepared
    cases exactId : idMatch (query p initial) (slotData p initial index)
    · have reject : qualifies (query p initial) (slotData p initial index) = false := by rw [qualifying, gate, exactId]; rfl
      simp only [exactId, Bool.false_eq_true, if_false] at after
      exact ⟨second, by simpa only [probeTrace, gate, exactId, reject, Bool.false_eq_true, if_false, if_true,
        Bool.true_eq, List.append_nil] using guards.append ids, by simpa only [reject, Bool.false_eq_true, if_false] using after⟩
    · simp only [exactId, if_pos rfl] at after
      obtain ⟨last, matched, result⟩ := endpoint_check callee entry listed after
      have eq : qualifies (query p initial) (slotData p initial index) = endpointMatch (query p initial) (slotData p initial index) := by
        rw [qualifying, gate, exactId]
        rfl
      refine ⟨last, ?_, ?_⟩
      · simpa only [probeTrace, gate, exactId, eq, Bool.true_eq, if_true, List.append_assoc] using
          guards.append (ids.append matched)
      · simpa only [eq] using result

end Discv5.RequestMatch.RISCV64
