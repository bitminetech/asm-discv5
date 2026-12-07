import Proofs.Discv5RequestMatchX86_64Guard
import Proofs.Discv5RequestMatchX86_64Call

namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def callEvent (s : Cpu) (ep : Bool) : Access :=
  ⟨sitePC s.rip (callSite ep), 5, none, some (spillAddress s 8, 8)⟩

def nodeTrace (s : Cpu) (index : Nat) : List Access :=
  [event s.rip 21, event s.rip 22, event s.rip 23, callEvent s false] ++
    compareEvents s.rip (compareAddress s index false) (compareQuery s false) (spillAddress s 8) ++
    [event s.rip 25, event s.rip 26]

def endpointTrace (s : Cpu) (index : Nat) : List Access :=
  [event s.rip 27, event s.rip 28, event s.rip 29, callEvent s true] ++
    compareEvents s.rip (compareAddress s index true) (compareQuery s true) (spillAddress s 8) ++
    [event s.rip 31, event s.rip 32]

def probeTrace (s : Cpu) (index : Nat) : List Access :=
  guardTrace s index ++
    if eligible s index then
      nodeTrace s index ++ if idMatch (query s) (slotData s index) then endpointTrace s index else []
    else []

private theorem equal_or_zero (a b : Nat → BitVec 8) :
    (Discv5.Reference.byteEqual a b 32 == 0#64) = !(Discv5.Reference.byteEqual a b 32 == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

private theorem afterCall {initial s t : Cpu} {i j : Site} {index count : Nat}
    (ready : LoopState initial s i index count) (cursor : Cursor initial j t) (saved : savedRegs s t)
    (stack : t.regs.rsp = spillAddress initial 7) : LoopState initial t j index count := by
  obtain ⟨rbx, rbp, r12, r13, r14, r15⟩ := saved
  exact ⟨cursor, rbx.trans ready.needle, rbp.trans ready.requestId, r12.trans ready.kind,
    r15.trans ready.scratch, r13.trans ready.slot, r14.trans ready.count, stack⟩

private theorem node_check {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {index count : Nat} (listed : index < slotCount) (ready : LoopState initial s 21 index count) :
    ∃ t, Replay initial.rip (continuation initial) s (nodeTrace initial index) t ∧
      LoopState initial t (if idMatch (query initial) (slotData initial index) then 27 else 35) index count := by
  obtain ⟨h21, c22⟩ := ready.cursor.moveAt (j := 22) entry .rdi .r13 3 rfl rfl
  obtain ⟨h22, c23⟩ := c22.moveAt (j := 23) entry .rsi .rbx 3 rfl rfl
  obtain ⟨h23, c24⟩ := c23.immAt (j := 24) entry .rdx 32 5 rfl rfl
  have before : LoopState initial _ 24 index count :=
    ⟨c24, ready.needle, ready.requestId, ready.kind, ready.scratch, ready.slot, ready.count, ready.stack⟩
  obtain ⟨u, ran, c25, sp, result, kept⟩ := invoke_compare callee entry false c24 index listed ready.stack
    (by change s.regs.r13 = slotAddress (table initial) index + 0#64
        rw [BitVec.add_zero]
        exact ready.slot) ready.needle rfl
  have still := afterCall before c25 kept sp
  obtain ⟨h25, c26, zf⟩ := c25.testAt (j := 26) entry rfl rfl
  let tested := testRax u (sitePC initial.rip 26)
  have zero : Cc.e.eval tested.flags = !(idMatch (query initial) (slotData initial index)) := by
    change tested.flags.zf = _
    rw [zf, result]
    exact equal_or_zero _ _
  have prefixRun := h21.append (h22.append (h23.append (ran.append h25)))
  cases found : idMatch (query initial) (slotData initial index)
  · obtain ⟨last, cursor⟩ := c26.branchAt (j := 35) entry .e 28 true rfl (zero.trans (congrArg Bool.not found)) rfl
    refine ⟨_, ?_, cursor, still.needle, still.requestId, still.kind, still.scratch, still.slot, still.count, still.stack⟩
    simpa only [nodeTrace, callEvent, callSite, if_false, Bool.false_eq_true, List.append_assoc,
      List.cons_append, List.nil_append] using prefixRun.append last
  · obtain ⟨last, cursor⟩ := c26.branchAt (j := 27) entry .e 28 false rfl (zero.trans (congrArg Bool.not found)) rfl
    refine ⟨_, ?_, cursor, still.needle, still.requestId, still.kind, still.scratch, still.slot, still.count, still.stack⟩
    simpa only [nodeTrace, callEvent, callSite, if_false, Bool.false_eq_true, List.append_assoc,
      List.cons_append, List.nil_append] using prefixRun.append last

private theorem endpoint_check {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {index count : Nat} (listed : index < slotCount) (ready : LoopState initial s 27 index count) :
    ∃ t, Replay initial.rip (continuation initial) s (endpointTrace initial index ++
      if endpointMatch (query initial) (slotData initial index) then [event initial.rip 33, event initial.rip 34] else []) t ∧
      (if endpointMatch (query initial) (slotData initial index) then
        Cursor initial 39 t ∧ t.regs.rax = slotAddress (table initial) index ∧ t.regs.rsp = spillAddress initial 7
       else LoopState initial t 35 index count) := by
  obtain ⟨h27, c28⟩ := ready.cursor.leaAt (j := 28) entry .rdi .r13 72 4 rfl rfl
  obtain ⟨h28, c29⟩ := c28.leaAt (j := 29) entry .rsi .r15 32 4 rfl rfl
  obtain ⟨h29, c30⟩ := c29.immAt (j := 30) entry .rdx 32 5 rfl rfl
  have before : LoopState initial _ 30 index count :=
    ⟨c30, ready.needle, ready.requestId, ready.kind, ready.scratch, ready.slot, ready.count, ready.stack⟩
  obtain ⟨u, ran, c31, sp, result, kept⟩ := invoke_compare callee entry true c30 index listed ready.stack
    (show s.regs.r13 + 72#64 = _ by rw [ready.slot]; rfl)
    (show s.regs.r15 + 32#64 = _ by rw [ready.scratch]; rfl) rfl
  have still := afterCall before c31 kept sp
  obtain ⟨h31, c32, zf⟩ := c31.testAt (j := 32) entry rfl rfl
  let tested := testRax u (sitePC initial.rip 32)
  have zero : Cc.e.eval tested.flags = !(endpointMatch (query initial) (slotData initial index)) := by
    change tested.flags.zf = _
    rw [zf, result]
    exact equal_or_zero _ _
  have prefixRun := h27.append (h28.append (h29.append (ran.append h31)))
  cases found : endpointMatch (query initial) (slotData initial index)
  · obtain ⟨last, cursor⟩ := c32.branchAt (j := 35) entry .e 5 true rfl (zero.trans (congrArg Bool.not found)) rfl
    refine ⟨tested.setRip (sitePC initial.rip 35), ?_, cursor, still.needle, still.requestId, still.kind,
      still.scratch, still.slot, still.count, still.stack⟩
    simpa only [endpointTrace, callEvent, callSite, if_pos rfl, Bool.false_eq_true, if_false, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append] using prefixRun.append last
  · obtain ⟨first, c33⟩ := c32.branchAt (j := 33) entry .e 5 false rfl (zero.trans (congrArg Bool.not found)) rfl
    obtain ⟨pick, c34⟩ := c33.moveAt (j := 34) entry .rax .r13 3 rfl rfl
    obtain ⟨exit, c39⟩ := c34.jumpAt (j := 39) entry 14 rfl rfl
    let at33 := tested.setRip (sitePC initial.rip 33)
    let at34 := movePC at33 .rax at33.regs.r13 (sitePC initial.rip 34)
    refine ⟨at34.setRip (sitePC initial.rip 39), ?_, c39, still.slot, still.stack⟩
    simpa only [endpointTrace, callEvent, callSite, if_pos rfl, List.append_assoc, List.cons_append,
      List.nil_append] using prefixRun.append (first.append (pick.append exit))

theorem qualifying (s : Cpu) (index : Nat) : qualifies (query s) (slotData s index) =
    (eligible s index && idMatch (query s) (slotData s index) && endpointMatch (query s) (slotData s index)) := rfl

theorem probe {a : Authority} {initial s : Cpu} (callee : CheckedCompare) (entry : Entry a initial) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState initial s 14 index count) :
    ∃ t, Replay initial.rip (continuation initial) s
      (probeTrace initial index ++
        if qualifies (query initial) (slotData initial index) then [event initial.rip 33, event initial.rip 34] else []) t ∧
      (if qualifies (query initial) (slotData initial index) then
        Cursor initial 39 t ∧ t.regs.rax = slotAddress (table initial) index ∧ t.regs.rsp = spillAddress initial 7
       else LoopState initial t 35 index count) := by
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
      exact ⟨second, by simpa only [probeTrace, gate, exactId, reject, Bool.false_eq_true, if_false, if_true,
        Bool.true_eq, List.append_nil] using guards.append ids, by simpa only [reject, Bool.false_eq_true, if_false] using after⟩
    · simp only [exactId, if_pos rfl] at after
      obtain ⟨last, matched, result⟩ := endpoint_check callee entry listed after
      have eq : qualifies (query initial) (slotData initial index) = endpointMatch (query initial) (slotData initial index) := by
        rw [qualifying, gate, exactId]
        rfl
      refine ⟨last, ?_, ?_⟩
      · simpa only [probeTrace, gate, exactId, eq, Bool.true_eq, if_true, List.append_assoc] using
          guards.append (ids.append matched)
      · simpa only [eq] using result

end Discv5.RequestMatch.X86_64
