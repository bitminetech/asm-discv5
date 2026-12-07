import Proofs.Discv5RequestMatchARM64Guard
import Proofs.Discv5RequestMatchARM64Call

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_other write_same)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def nodeTrace (s : State) (index : Nat) : List Access :=
  [event s.pc 26, event s.pc 27, event s.pc 28, event s.pc 29] ++
    compareEvents s.pc (compareAddress s index false) (compareQuery s false) ++ [event s.pc 30]

def endpointTrace (s : State) (index : Nat) : List Access :=
  [event s.pc 31, event s.pc 32, event s.pc 33, event s.pc 34, event s.pc 35] ++
    compareEvents s.pc (compareAddress s index true) (compareQuery s true) ++ [event s.pc 36]

def probeTrace (s : State) (index : Nat) : List Access :=
  guardTrace s index ++
    if eligible s index then
      nodeTrace s index ++ if idMatch (query s) (slotData s index) then endpointTrace s index else []
    else []

private theorem equal_or_zero (a b : Nat → BitVec 8) :
    (Discv5.Reference.byteEqual a b 32 == 0#64) = !(Discv5.Reference.byteEqual a b 32 == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

private theorem node_check {initial s : State} (callee : CheckedCompare) (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 26 index count) :
    ∃ t, Replay initial.pc (returnPC initial) s (nodeTrace initial index) t ∧
      LoopState initial t (if idMatch (query initial) (slotData initial index) then 31 else 39) index count := by
  obtain ⟨h26, c27⟩ := ready.cursor.moveAt (j := 27) entry 0 22 (by decide) (by decide) rfl rfl
  obtain ⟨h27, c28⟩ := c27.moveAt (j := 28) entry 1 19 (by decide) (by decide) rfl rfl
  obtain ⟨h28, c29⟩ := c28.constantAt (j := 29) entry 2 32 (by decide) (by decide) rfl rfl
  have k27 := ready.transferWrite 0 (by decide) _ c27
  have k28 := k27.transferWrite 1 (by decide) _ c28
  have k29 := k28.transferWrite 2 (by decide) _ c29
  obtain ⟨t, ran, c30, result, keep⟩ := call_compare callee entry false c29 index listed
    (by change s.readReg64 (.gpr 22) = slotAddress (table initial) index + 0#64
        rw [BitVec.add_zero]
        exact ready.slot) ready.needle rfl
  have still : LoopState initial t 30 index count := k29.transfer c30 (fun r lo hi =>
    keep r (by omega) (fun eq => by rw [eq] at hi; contradiction))
  have zero : (t.readReg .W64 .x0 == 0#64) = !(idMatch (query initial) (slotData initial index)) := by
    change (t.readReg64 .x0 == 0#64) = _
    rw [result]
    exact equal_or_zero _ _
  cases found : idMatch (query initial) (slotData initial index)
  · obtain ⟨jump, done⟩ := c30.cbzAt (j := 39) entry .W64 0 36 true rfl (zero.trans (congrArg Bool.not found)) rfl
    exact ⟨_, h26.append (h27.append (h28.append (ran.append jump))), still.transfer done (fun _ _ _ => rfl)⟩
  · obtain ⟨jump, done⟩ := c30.cbzAt (j := 31) entry .W64 0 36 false rfl (zero.trans (congrArg Bool.not found)) rfl
    exact ⟨_, h26.append (h27.append (h28.append (ran.append jump))), still.transfer done (fun _ _ _ => rfl)⟩

private theorem endpoint_arg {initial s : State} (entry : Entry initial) (cursor : Cursor initial 33 s)
    (base : s.readReg64 (.gpr 28) = initial.readReg64 .x0) (small : s.readReg64 .x1 = 32#64) :
    let t := writeAt s 1 (endpoint initial) (sitePC initial.pc 34)
    Replay initial.pc (returnPC initial) s [event initial.pc 33] t ∧ Cursor initial 34 t := by
  apply cursor.write entry 1 _ (by decide)
  · change execInstWithSvc noSyscalls (.addSubShift .W64 .ADD .x1 (.gpr 28) .x1 .LSL 0) s = _
    have flags : (evalAddSub .W64 .ADD (s.readReg64 (.gpr 28)) (s.readReg64 .x1) none).2 = none := rfl
    simp only [execInstWithSvc, execAddSubShift, shiftVal, shift64, show (0 : Nat) % 64 = 0 from rfl,
      BitVec.shiftLeft_zero, State.readReg]
    rw [Discv5.Model.Closer.ARM64.add_exact, flags, base, small]
    have h : s.pc + 4#64 = sitePC initial.pc 34 := cursor.pc.symm ▸ site_add initial.pc 33 34 4#64 rfl
    change writeAt s 1 (endpoint initial) (s.pc + 4#64) = _
    rw [h]
  · exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

private theorem endpoint_check {initial s : State} (callee : CheckedCompare) (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 31 index count) :
    ∃ t, Replay initial.pc (returnPC initial) s (endpointTrace initial index ++
      if endpointMatch (query initial) (slotData initial index) then [event initial.pc 37, event initial.pc 38] else []) t ∧
      (if endpointMatch (query initial) (slotData initial index) then
        Cursor initial 43 t ∧ t.readReg64 .x0 = slotAddress (table initial) index
       else LoopState initial t 39 index count) := by
  obtain ⟨h31, c32⟩ := ready.cursor.addAt (j := 32) entry 0 22 72 (by decide) (by decide) rfl rfl
  obtain ⟨h32, c33⟩ := c32.constantAt (j := 33) entry 1 32 (by decide) (by decide) rfl rfl
  have k32 := ready.transferWrite 0 (by decide) _ c32
  have k33 := k32.transferWrite 1 (by decide) _ c33
  obtain ⟨h33, c34⟩ := endpoint_arg entry c33 k33.scratch rfl
  have k34 := k33.transferWrite 1 (by decide) _ c34
  obtain ⟨h34, c35⟩ := c34.constantAt (j := 35) entry 2 32 (by decide) (by decide) rfl rfl
  have k35 := k34.transferWrite 2 (by decide) _ c35
  obtain ⟨t, ran, c36, result, keep⟩ := call_compare callee entry true c35 index listed
    (by change s.readReg64 (.gpr 22) + 72#64 = slotAddress (table initial) index + 72#64
        rw [ready.slot]) rfl rfl
  have still : LoopState initial t 36 index count := k35.transfer c36 (fun r lo hi =>
    keep r (by omega) (fun eq => by rw [eq] at hi; contradiction))
  have zero : (t.readReg .W64 .x0 == 0#64) = !(endpointMatch (query initial) (slotData initial index)) := by
    change (t.readReg64 .x0 == 0#64) = _
    rw [result]
    exact equal_or_zero _ _
  have first := h31.append (h32.append (h33.append (h34.append ran)))
  cases found : endpointMatch (query initial) (slotData initial index)
  · obtain ⟨jump, done⟩ := c36.cbzAt (j := 39) entry .W64 0 12 true rfl (zero.trans (congrArg Bool.not found)) rfl
    refine ⟨t.setPC (sitePC initial.pc 39), ?_, still.transfer done (fun _ _ _ => rfl)⟩
    simpa only [endpointTrace, Bool.false_eq_true, if_false, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc] using first.append jump
  · obtain ⟨jump, c37⟩ := c36.cbzAt (j := 37) entry .W64 0 12 false rfl (zero.trans (congrArg Bool.not found)) rfl
    obtain ⟨picked, c38⟩ := c37.moveAt (j := 38) entry 0 22 (by decide) (by decide) rfl rfl
    obtain ⟨exit, c43⟩ := c38.jumpAt (j := 43) entry 20 rfl rfl
    let at37 := t.setPC (sitePC initial.pc 37)
    let at38 := writeAt at37 0 (at37.readReg64 (.gpr 22)) (sitePC initial.pc 38)
    refine ⟨at38.setPC (sitePC initial.pc 43), ?_, c43, ?_⟩
    · simpa only [endpointTrace, if_pos rfl, List.cons_append, List.nil_append, List.append_assoc] using
        first.append (jump.append (picked.append exit))
    · change at38.readReg64 (.gpr 0) = _
      unfold at38
      rw [write_same _ 0 _ _ (by decide)]
      exact still.slot

theorem qualifying (s : State) (index : Nat) : qualifies (query s) (slotData s index) =
    (eligible s index && idMatch (query s) (slotData s index) && endpointMatch (query s) (slotData s index)) := rfl

theorem probe {initial s : State} (callee : CheckedCompare) (entry : Entry initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 18 index count) :
    ∃ t, Replay initial.pc (returnPC initial) s
      (probeTrace initial index ++
        if qualifies (query initial) (slotData initial index) then [event initial.pc 37, event initial.pc 38] else []) t ∧
      (if qualifies (query initial) (slotData initial index) then
        Cursor initial 43 t ∧ t.readReg64 .x0 = slotAddress (table initial) index
       else LoopState initial t 39 index count) := by
  obtain ⟨first, guards, prepared⟩ := guard_slots entry listed ready
  cases gate : eligible initial index
  · have reject : qualifies (query initial) (slotData initial index) = false := by rw [qualifying, gate]; rfl
    simp only [gate, Bool.false_eq_true, if_false] at prepared
    exact ⟨first, by simpa only [probeTrace, gate, reject, Bool.false_eq_true, if_false, List.append_nil] using guards,
      by simpa only [reject, Bool.false_eq_true, if_false] using prepared⟩
  · simp only [gate, if_pos rfl] at prepared
    obtain ⟨second, ids, after⟩ := node_check callee entry listed prepared
    cases exactId : idMatch (query initial) (slotData initial index)
    · have reject : qualifies (query initial) (slotData initial index) = false := by rw [qualifying, gate, exactId]; rfl
      simp only [exactId, Bool.false_eq_true, if_false] at after
      exact ⟨second, by simpa only [probeTrace, gate, exactId, reject, Bool.false_eq_true, if_false, if_true, Bool.true_eq,
        List.append_nil] using guards.append ids, by simpa only [reject, Bool.false_eq_true, if_false] using after⟩
    · simp only [exactId, if_pos rfl] at after
      obtain ⟨last, matched, result⟩ := endpoint_check callee entry listed after
      have eq : qualifies (query initial) (slotData initial index) = endpointMatch (query initial) (slotData initial index) := by
        rw [qualifying, gate, exactId]
        rfl
      refine ⟨last, ?_, ?_⟩
      · simpa only [probeTrace, gate, exactId, eq, Bool.true_eq, if_true, List.append_assoc] using
          guards.append (ids.append matched)
      · simpa only [eq] using result

end Discv5.RequestMatch.ARM64
