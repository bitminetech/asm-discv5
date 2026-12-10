import Proofs.Discv5NodeAddARM64IPFitsStack

namespace Discv5.IPFits.ARM64
open Arm64 Discv5.Baseline Discv5.NodeAdd.ARM64
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

theorem policy_nested {base outer : Address} {initial s : State} (entry : Entry initial) (cursor : Cursor initial 21 s)
    (args : Arguments initial s) (away : ∀ e ∈ policyTrace initial, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧ Cursor initial 26 t ∧ Arguments initial t ∧
      (t.readReg64 (.gpr 26)).toNat = (policy initial).prefix (candidate initial) ∧ trace.length ≤ 5 ∧ TraceGranted initial trace ∧ trace = policyTrace initial := by
  let family := candidateBase initial + 8#64
  let p4 := stateBase initial + 0x818#64
  have granted : s.mem.canRead family 8 = true := by
    rw [cursor.mem]
    simpa only [family, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (candidate_word entry 0 (by decide)).1
  obtain ⟨load, c22⟩ := cursor.loadWordAt (j := 22) entry 9 19 8#64 family rfl (by decide)
    (by rw [args.candidate]) granted rfl rfl
  let u := writeAt s 9 (s.mem.read64 family) (sitePC initial.pc 22)
  have argU : Arguments initial u := args.write_scratch 9 _ _ (by decide)
  have address4 : stateBase initial + 0x808#64 + BitVec.ofNat 64 16 = p4 := by
    rw [BitVec.add_assoc]
    rfl
  have reads4 := policy_load entry c22.mem 16 (by decide)
  change u.mem.canRead (stateBase initial + 0x808#64 + BitVec.ofNat 64 16) 8 = true ∧
    u.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 16) =
      initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 16) at reads4
  rw [address4] at reads4
  obtain ⟨ipv4, c23⟩ := c22.loadWordAt (j := 23) entry 26 27 0x818#64 p4 rfl (by decide)
    (by rw [argU.base]) reads4.1 rfl rfl
  let v := writeAt u 26 (u.mem.read64 p4) (sitePC initial.pc 23)
  have argsV : Arguments initial v := argU.write_other 26 _ _ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨cmp, c24⟩ := compare_four entry c23
  let w := (v.setPState (compareFlags (v.readReg64 (.gpr 9)) 4)).setPC (sitePC initial.pc 24)
  have srcFam : (spilled initial).read64 family = (candidate initial).family := congrArg Endpoint.family (candidate_spill entry)
  have fam : v.readReg64 (.gpr 9) = (candidate initial).family := by
    unfold v u
    rw [write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide), cursor.mem]
    exact srcFam
  have branchValue : ConditionHolds .EQ w.pstate = ((candidate initial).family == 4) := by
    change (compareFlags (v.readReg64 (.gpr 9)) 4).z = _
    rw [compare_zero, fam]
    rfl
  have famSafe : ReadGrant initial family 8 := by
    simpa only [candidateLoan, family, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      grant_candidate (off := 0) (width := 8) entry (by decide)
  have p4Safe : ReadGrant initial p4 8 := grant_policy_shift (off := 16) (width := 8) entry (by decide)
  have a21 := away ⟨sitePC initial.pc 21,some (family,8),none⟩ (by simp [policyTrace,family])
  have a22 := away ⟨sitePC initial.pc 22,some (p4,8),none⟩ (by simp [policyTrace,p4])
  have a23 := away (event initial.pc 23) (by simp [policyTrace])
  have a24 := away (event initial.pc 24) (by simp [policyTrace])
  have r21 := load.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c22.sp) a21
  have r22 := ipv4.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c22.sp) (Or.inr c23.sp) a22
  have r23 := cmp.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c23.sp) (Or.inr c24.sp) a23
  have safe := (TraceGranted.one (caller_read_granted entry 21 famSafe)).append
    ((TraceGranted.one (caller_read_granted entry 22 p4Safe)).append
      ((TraceGranted.plain entry 23).append (TraceGranted.plain entry 24)))
  cases isFour : ((candidate initial).family == 4) with
  | true =>
    obtain ⟨jump, next⟩ := c24.condAt (j := 26) entry .EQ 8 true rfl (branchValue.trans isFour) rfl
    have r24 := jump.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c24.sp) (Or.inr next.sp) a24
    have value : (v.readReg64 (.gpr 26)).toNat = (policy initial).prefix (candidate initial) := by
      unfold v
      rw [write_same _ _ _ _ (by decide), reads4.2]
      simp only [Policy.prefix, isFour, if_true]
      rfl
    exact ⟨_, [⟨sitePC initial.pc 21,some (family,8),none⟩, ⟨sitePC initial.pc 22,some (p4,8),none⟩,
      event initial.pc 23,event initial.pc 24], r21.append (r22.append (r23.append r24)), next,
      ⟨argsV.candidate, argsV.bucket, argsV.excluded, argsV.base⟩, value, by change 4 ≤ 5; decide, safe, by simp [policyTrace, beq_iff_eq.mp isFour, family, p4, event]⟩
  | false =>
    obtain ⟨jump, c25⟩ := c24.condAt (j := 25) entry .EQ 8 false rfl (branchValue.trans isFour) rfl
    have r24 := jump.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c24.sp) (Or.inr c25.sp) a24
    let x := w.setPC (sitePC initial.pc 25)
    let p6 := stateBase initial + 0x820#64
    have eq6 : stateBase initial + 0x808#64 + BitVec.ofNat 64 24 = p6 := by rw [BitVec.add_assoc]; rfl
    have reads6 := policy_load entry c25.mem 24 (by decide)
    change x.mem.canRead (stateBase initial + 0x808#64 + BitVec.ofNat 64 24) 8 = true ∧
      x.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 24) =
        initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 24) at reads6
    rw [eq6] at reads6
    have baseReg : x.readReg64 (.gpr 27) = stateBase initial := argsV.base
    obtain ⟨ipv6, next⟩ := c25.loadWordAt (j := 26) entry 26 27 0x820#64 p6 rfl (by decide)
      (by rw [baseReg]) reads6.1 rfl rfl
    have not4 : (candidate initial).family ≠ (4 : Address) := beq_eq_false_iff_ne.mp isFour
    have a25 := away ⟨sitePC initial.pc 25,some (p6,8),none⟩ (by
      unfold policyTrace
      rw [if_neg not4]
      simp [p6])
    have r25 := ipv6.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c25.sp) (Or.inr next.sp) a25
    have value : (x.mem.read64 p6).toNat = (policy initial).prefix (candidate initial) := by
      rw [reads6.2]
      simp only [Policy.prefix, isFour, Bool.false_eq_true, if_false]
      rfl
    have argsX : Arguments initial x := ⟨argsV.candidate, argsV.bucket, argsV.excluded, argsV.base⟩
    have p6Safe : ReadGrant initial p6 8 := grant_policy_shift (off := 24) (width := 8) entry (by decide)
    refine ⟨_, [⟨sitePC initial.pc 21,some (family,8),none⟩, ⟨sitePC initial.pc 22,some (p4,8),none⟩,
      event initial.pc 23,event initial.pc 24,⟨sitePC initial.pc 25,some (p6,8),none⟩],
      r21.append (r22.append (r23.append (r24.append r25))), next,
      argsX.write_other 26 _ _ (by decide) (by decide) (by decide) (by decide), ?_, by change 5 ≤ 5; decide, safe.append (TraceGranted.one (caller_read_granted entry 25 p6Safe)), by
        unfold policyTrace
        rw [if_neg (show (candidate initial).family ≠ (4 : Address) from beq_eq_false_iff_ne.mp isFour)]
        rfl⟩
    rw [write_same _ _ _ _ (by decide)]
    exact value



private theorem sub_flag_result (a : Address) :
    (AddWithCarry64 a (~~~1#64) true).1 = a - 1#64 := by
  change (1#65 + ((~~~1#64).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~1#64 + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~1#64), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]


theorem advance_nested {base outer : Address} {initial s : State} (entry : Entry initial) (cursor : Cursor initial 53 s)
    {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) (listed : i < slots)
    (away : ∀ e ∈ advanceTrace initial, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial (if i + 1 < slots then 30 else 56) t ∧ LoopArgs initial t (i + 1) counts ∧
      trace.length = 3 ∧ TraceGranted initial trace ∧ trace = advanceTrace initial := by
  let callerPC := initial.pc
  obtain ⟨add, c54⟩ := cursor.addAt (j := 54) entry 22 22 448 rfl (by decide) rfl rfl
  let u := writeAt s 22 (s.readReg64 (.gpr 22) + 448) (sitePC callerPC 54)
  let a := u.readReg64 (.gpr 23)
  let v := advanceSlot callerPC s
  have native : (program callerPC).evalInst instructions[54]! u = v := by
    change (u.writeReg64 (.gpr 23) (AddWithCarry64 a (~~~1#64) true).1 |>.setPState
      (compareFlags a 1) |>.advancePC) = _
    rw [sub_flag_result]
    have next : u.pc + 4#64 = sitePC callerPC 55 := site_add _ 54 55 _ (by decide)
    change ((u.writeReg64 (.gpr 23) (a - 1#64)).setPState (compareFlags a 1)).setPC (u.pc + 4#64) = _
    rw [next]
    rfl
  have obs : observe u instructions[54]! = event callerPC 54 := rfl
  have sub := c54.instruction entry native obs
  have fc : CoreFrame u v := (core_write u 23 (a - 1) _ rfl).trans (core_flags _ _ _)
  have c55 : Cursor initial 55 v := ⟨rfl, c54.live, c54.mem, c54.sp, c54.frame.trans fc⟩
  have count : a = BitVec.ofNat 64 (slots - i) :=
    (write_other _ _ _ _ _ (by decide)).trans args.count
  have small : slots - i < 2^64 := by unfold slots; omega
  have select : ConditionHolds .NE v.pstate = decide (i + 1 < slots) := by
    change (!(compareFlags a 1).z) = _
    rw [compare_zero, count]
    have numeric : BitVec.ofNat 64 (slots - i) = (1 : Address) ↔ slots - i = 1 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      rfl
    change (!decide (BitVec.ofNat 64 (slots - i) = (1 : Address))) = _
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro left
      by_cases h : slots - i = 1
      · simp [numeric.mpr h] at left
      · exact decide_eq_true (by omega)
    · intro right
      have ahead := of_decide_eq_true right
      have h := show ¬ BitVec.ofNat 64 (slots - i) = (1 : Address) from fun eq => by have := numeric.mp eq; omega
      have dec : decide (BitVec.ofNat 64 (slots - i) = (1 : Address)) = false := decide_eq_false h
      rw [dec]
      rfl
  let dest : Site := if i + 1 < slots then 30 else 56
  have way : BitVec.ofNat 64 (4 * (55 : Site).val) +
      (if decide (i + 1 < slots) then (-100#64) else 4#64) = BitVec.ofNat 64 (4 * dest.val) := by
    unfold dest
    by_cases next : i + 1 < slots <;> simp [next] <;> decide
  obtain ⟨branch, next⟩ := c55.condAt (j := dest) entry .NE (-100) (decide (i + 1 < slots)) rfl select way
  have dec : a - 1#64 = BitVec.ofNat 64 (slots - (i + 1)) := by
    rw [count, show slots - i = (slots - (i + 1)) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have pointerNext : s.readReg64 (.gpr 22) + 448#64 = slotBase initial (i + 1) := by
    rw [args.pointer, slotBase, slotBase, BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 (i * stride) + BitVec.ofNat 64 448 = BitVec.ofNat 64 ((i + 1) * stride)
    rw [← BitVec.ofNat_add, show i * stride + 448 = (i + 1) * stride by unfold stride; omega]
  have a53 := away (event initial.pc 53) (by simp [advanceTrace])
  have a54 := away (event initial.pc 54) (by simp [advanceTrace])
  have a55 := away (event initial.pc 55) (by simp [advanceTrace])
  have r53 := add.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c54.sp) a53
  have r54 := sub.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c54.sp) (Or.inr c55.sp) a54
  have r55 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c55.sp) (Or.inr next.sp) a55
  refine ⟨_, advanceTrace initial, r53.append (r54.append r55), next, ⟨?_, pointerNext, dec, args.tableCount, args.bucketCount, args.bits⟩, rfl,
    (TraceGranted.one (plain_granted entry 53)).append
      ((TraceGranted.one (plain_granted entry 54)).append (TraceGranted.one (plain_granted entry 55))), rfl⟩
  have keep := (args.args.write_other 22 (s.readReg64 (.gpr 22) + 448) (sitePC callerPC 54) (by decide) (by decide) (by decide) (by decide)).write_other
    23 (a - 1) (sitePC callerPC 55) (by decide) (by decide) (by decide) (by decide)
  exact ⟨keep.candidate, keep.bucket, keep.excluded, keep.base⟩


theorem count_nested {base outer : Address} {initial s : State} (entry : Entry initial) (cursor : Cursor initial 48 s)
    {i : Nat} {counts : Counts} (listed : i < slots) (args : LoopArgs initial s i counts)
    (away : ∀ e ∈ countTrace initial i, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial 53 t ∧ LoopArgs initial t i
        (counts.1 + 1, counts.2 + (if inBucket initial i then 1 else 0)) ∧ trace.length ≤ 5 ∧ TraceGranted initial trace ∧ trace = countTrace initial i := by
  let callerPC := initial.pc
  obtain ⟨add, c49⟩ := cursor.addAt (j := 49) entry 24 24 1 rfl (by decide) rfl rfl
  let u := writeAt s 24 (s.readReg64 (.gpr 24) + 1) (sitePC callerPC 49)
  let p := slotBase initial i + 0x69#64
  have addr : u.readReg64 (.gpr 22) + 0x69#64 = p := by
    change s.readReg64 (.gpr 22) + 0x69#64 = p
    rw [args.pointer]
  have grant : u.mem.canRead p 1 = true := by
    change s.mem.canRead p 1 = true
    rw [cursor.mem]
    exact slot_read entry listed (off := 105) (width := 1) (by decide)
  obtain ⟨load, c50⟩ := c49.loadByteAt (j := 50) entry 9 22 0x69#64 p rfl (by decide) addr grant rfl rfl
  let v := writeAt u 9 (u.mem.read8 p |>.zeroExtend 64) (sitePC callerPC 50)
  obtain ⟨compare, c51⟩ := c50.compareAt (j := 51) entry (.gpr 9) (.gpr 20) rfl rfl
  let w := (v.setPState (compareFlags (v.readReg64 (.gpr 9)) (v.readReg64 (.gpr 20)))).setPC (sitePC callerPC 51)
  have reg : v.readReg64 (.gpr 9) = (slot initial i).bucket.zeroExtend 64 := by
    change (s.mem.read8 p).zeroExtend 64 = _
    rw [cursor.mem]
    exact congrArg (fun a : BitVec 8 => a.zeroExtend 64) (slot_tag entry listed (off := 105) (by decide))
  have test : ConditionHolds .NE w.pstate = !(inBucket initial i) := by
    change (!(compareFlags (v.readReg64 (.gpr 9)) (s.readReg64 (.gpr 20))).z) = _
    rw [compare_zero, reg, args.args.bucket]
    rfl
  have argU : Arguments initial u := args.args.write_other 24 _ _ (by decide) (by decide) (by decide) (by decide)
  have argV : Arguments initial v := argU.write_scratch 9 _ _ (by decide)
  have table : v.readReg64 (.gpr 24) = BitVec.ofNat 64 (counts.1 + 1) := by
    change s.readReg64 (.gpr 24) + 1 = _
    rw [args.tableCount, BitVec.ofNat_add]
    rfl
  have a48 := away (event initial.pc 48) (by simp [countTrace])
  have a49 := away ⟨sitePC initial.pc 49,some (p,1),none⟩ (by simp [countTrace,p])
  have a50 := away (event initial.pc 50) (by simp [countTrace])
  have a51 := away (event initial.pc 51) (by simp [countTrace])
  have r48 := add.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c49.sp) a48
  have r49 := load.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c49.sp) (Or.inr c50.sp) a49
  have r50 := compare.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c50.sp) (Or.inr c51.sp) a50
  let before := r48.append (r49.append r50)
  have readSafe : ReadGrant initial p 1 := grant_slot (off := 105) (width := 1) entry listed (by decide)
  have safe := (TraceGranted.plain entry 48).append
    ((TraceGranted.one (caller_read_granted entry 49 readSafe)).append
      ((TraceGranted.plain entry 50).append (TraceGranted.plain entry 51)))
  cases same : inBucket initial i with
  | false =>
    have take : ConditionHolds .NE w.pstate = true := by rw [test, same]; rfl
    obtain ⟨skip, at53⟩ := c51.condAt (j := 53) entry .NE 8 true rfl take rfl
    have r51 := skip.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c51.sp) (Or.inr at53.sp) a51
    exact ⟨_, [event initial.pc 48,⟨sitePC initial.pc 49,some (p,1),none⟩,event initial.pc 50,event initial.pc 51],
      before.append r51, at53, ⟨⟨argV.candidate, argV.bucket, argV.excluded, argV.base⟩, args.pointer, args.count, table, args.bucketCount, args.bits⟩,
      by change 4 ≤ 5; decide, safe, by simp [countTrace, same, event, p]⟩
  | true =>
    have take : ConditionHolds .NE w.pstate = false := by rw [test, same]; rfl
    obtain ⟨branch, c52⟩ := c51.condAt (j := 52) entry .NE 8 false rfl take rfl
    have r51 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c51.sp) (Or.inr c52.sp) a51
    let x := w.setPC (sitePC callerPC 52)
    obtain ⟨inc, c53⟩ := c52.addAt (j := 53) entry 25 25 1 rfl (by decide) rfl rfl
    have a52 := away (event initial.pc 52) (by simp [countTrace,same])
    have r52 := inc.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c52.sp) (Or.inr c53.sp) a52
    have at52 : Arguments initial x := ⟨argV.candidate, argV.bucket, argV.excluded, argV.base⟩
    refine ⟨_, [event initial.pc 48,⟨sitePC initial.pc 49,some (p,1),none⟩,event initial.pc 50,event initial.pc 51,event initial.pc 52],
      before.append (r51.append r52), c53,
      ⟨at52.write_other 25 _ _ (by decide) (by decide) (by decide) (by decide),
        args.pointer, args.count, table, ?_, args.bits⟩, by change 5 ≤ 5; decide, safe.append (TraceGranted.plain entry 52), by simp [countTrace, same, event, p]⟩
    change s.readReg64 (.gpr 25) + 1 = _
    rw [args.bucketCount, BitVec.ofNat_add]
    rfl



theorem slot_gate_nested {base outer : Address} {initial s : State} (entry : Entry initial) (cursor : Cursor initial 30 s)
    {i : Nat} {counts : Counts} (listed : i < slots) (args : LoopArgs initial s i counts)
    (away : ∀ e ∈ slotGateTrace initial i, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial (if eligible initial i then 38 else 53) t ∧ LoopArgs initial t i counts ∧ trace.length ≤ 8 ∧ TraceGranted initial trace ∧ trace = slotGateTrace initial i := by
  let marker := slotBase initial i + 0x68#64
  have readGrant : s.mem.canRead marker 1 = true := by
    rw [cursor.mem]
    exact slot_read entry listed (off := 104) (width := 1) (by decide)
  have readSafe : ReadGrant initial marker 1 := grant_slot (off := 104) (width := 1) entry listed (by decide)
  have firstSafe := (TraceGranted.one (caller_read_granted entry 30 readSafe)).append (TraceGranted.plain entry 31)
  obtain ⟨load, c31⟩ := cursor.loadByteAt (j := 31) entry 9 22 0x68#64 marker rfl (by decide)
    (by rw [args.pointer]) readGrant rfl rfl
  have a30 := away ⟨sitePC initial.pc 30,some (marker,1),none⟩ (by simp [slotGateTrace,marker])
  have a31 := away (event initial.pc 31) (by simp [slotGateTrace])
  have r30 := load.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c31.sp) a30
  let u := writeAt s 9 ((s.mem.read8 marker).zeroExtend 64) (sitePC initial.pc 31)
  have argsU : LoopArgs initial u i counts := args.scratch 9 _ _ (by decide)
  have width : (u.readReg .W32 (.gpr 9) == 0#64) = !(slot initial i).active := by
    change ((((u.readReg64 (.gpr 9)).truncate 32).zeroExtend 64) == 0#64) = _
    unfold u
    rw [write_same _ _ _ _ (by decide), cursor.mem]
    have actual := slot_tag entry listed (off := 104) (by decide)
    change (spilled initial).read8 marker = initial.mem.read8 marker at actual
    rw [actual]
    have byteTest (b : BitVec 8) :
        ((((b.zeroExtend 64).truncate 32).zeroExtend 64) == 0#64) = !(b != 0) := by
      by_cases zero : b = 0
      · subst b
        rfl
      · have check : ((b.zeroExtend 64).truncate 32).zeroExtend 64 ≠ 0 := by
          intro eq
          apply zero
          apply BitVec.toNat_inj.mp
          have value := congrArg BitVec.toNat eq
          have small := b.isLt
          change b.toNat < 256 at small
          simpa only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (show b.toNat < 2^64 by omega),
            Nat.mod_eq_of_lt (show b.toNat < 2^32 by omega)] using value
        have eq64 : ((((b.zeroExtend 64).truncate 32).zeroExtend 64) == 0#64) = false :=
          Bool.eq_false_iff.mpr (fun equal => check (beq_iff_eq.mp equal))
        have ne8 : (b != 0#8) = true := bne_iff_ne.mpr zero
        exact eq64.trans (congrArg Bool.not ne8.symm)
    exact byteTest _
  cases active : (slot initial i).active with
  | false =>
    have test : (u.readReg .W32 (.gpr 9) == 0#64) = true := by rw [width, active]; rfl
    obtain ⟨skip, done⟩ := c31.cbzAt (j := 53) entry .W32 9 88 true rfl test rfl
    have r31 := skip.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c31.sp) (Or.inr done.sp) a31
    have notEligible : eligible initial i = false := by simp [eligible, active]
    rw [notEligible]
    exact ⟨_, [⟨sitePC initial.pc 30,some (marker,1),none⟩,event initial.pc 31], r30.append r31, done, argsU.keep (fun _ _ _ => rfl), by change 2 ≤ 8; decide, firstSafe, by simp [slotGateTrace, active, marker, event]⟩
  | true =>
    have test : (u.readReg .W32 (.gpr 9) == 0#64) = false := by rw [width, active]; rfl
    obtain ⟨alive, c32⟩ := c31.cbzAt (j := 32) entry .W32 9 88 false rfl test rfl
    let v := u.setPC (sitePC initial.pc 32)
    obtain ⟨exclude, c33⟩ := c32.compareAt (j := 33) entry (.gpr 22) (.gpr 21) rfl rfl
    let q := (v.setPState (compareFlags (v.readReg64 (.gpr 22)) (v.readReg64 (.gpr 21)))).setPC (sitePC initial.pc 33)
    have excluded : ConditionHolds .EQ q.pstate = decide (slotBase initial i = initial.readReg64 .x3) := by
      change (compareFlags (u.readReg64 (.gpr 22)) (u.readReg64 (.gpr 21))).z = _
      rw [compare_zero, argsU.pointer, argsU.args.excluded]
    have a32 := away (event initial.pc 32) (by simp [slotGateTrace,active])
    have a33 := away (event initial.pc 33) (by simp [slotGateTrace,active])
    have r31 := alive.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c31.sp) (Or.inr c32.sp) a31
    have r32 := exclude.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c32.sp) (Or.inr c33.sp) a32
    have first := r30.append (r31.append r32)
    by_cases member : slotBase initial i = initial.readReg64 .x3
    · have test : ConditionHolds .EQ q.pstate = true := by rw [excluded, decide_eq_true member]
      obtain ⟨skip, done⟩ := c33.condAt (j := 53) entry .EQ 80 true rfl test rfl
      have r33 := skip.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c33.sp) (Or.inr done.sp) a33
      have notEligible : eligible initial i = false := by simp [eligible, slot, member]
      rw [notEligible]
      exact ⟨_, [⟨sitePC initial.pc 30,some (marker,1),none⟩,event initial.pc 31,event initial.pc 32,event initial.pc 33], first.append r33, done, argsU.keep (fun _ _ _ => rfl), by change 4 ≤ 8; decide, firstSafe.append ((TraceGranted.plain entry 32).append (TraceGranted.plain entry 33)), by simp [slotGateTrace, active, member, marker, event]⟩
    · have test : ConditionHolds .EQ q.pstate = false := by rw [excluded, decide_eq_false member]
      obtain ⟨proceed, c34⟩ := c33.condAt (j := 34) entry .EQ 80 false rfl test rfl
      let w := q.setPC (sitePC initial.pc 34)
      let p := slotBase initial i + 0x50#64
      have allowed : w.mem.canRead p 8 = true := by
        change s.mem.canRead p 8 = true
        rw [cursor.mem]
        exact slot_read entry listed (off := 80) (width := 8) (by decide)
      have slotAddr : w.readReg64 (.gpr 22) + 0x50#64 = p := by
        change u.readReg64 (.gpr 22) + 0x50#64 = p
        rw [argsU.pointer]
      obtain ⟨slotRead, c35⟩ := c34.loadWordAt (j := 35) entry 9 22 0x50#64 p rfl
        (by decide) slotAddr allowed rfl rfl
      let y := writeAt w 9 (w.mem.read64 p) (sitePC initial.pc 35)
      let addr := candidateBase initial + 8#64
      have readCandidate : y.mem.canRead addr 8 = true := by
        change s.mem.canRead addr 8 = true
        rw [cursor.mem]
        simpa only [addr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          (candidate_word entry 0 (by decide)).1
      have candAddr : y.readReg64 (.gpr 19) + 8#64 = addr := by
        change u.readReg64 (.gpr 19) + 8#64 = addr
        rw [argsU.args.candidate]
      obtain ⟨candRead, c36⟩ := c35.loadWordAt (j := 36) entry 10 19 8#64 addr rfl
        (by decide) candAddr readCandidate rfl rfl
      let z := writeAt y 10 (y.mem.read64 addr) (sitePC initial.pc 36)
      obtain ⟨compare, c37⟩ := c36.compareAt (j := 37) entry (.gpr 9) (.gpr 10) rfl rfl
      let endCompare := (z.setPState (compareFlags (z.readReg64 (.gpr 9)) (z.readReg64 (.gpr 10)))).setPC
        (sitePC initial.pc 37)
      have slotFam : z.readReg64 (.gpr 9) = (slot initial i).endpoint.family := by
        change s.mem.read64 p = _
        rw [cursor.mem]
        exact slot_family entry listed
      have candFam : z.readReg64 (.gpr 10) = (candidate initial).family := by
        change s.mem.read64 addr = _
        rw [cursor.mem]
        exact congrArg Endpoint.family (candidate_spill entry)
      have select : ConditionHolds .NE endCompare.pstate = !(eligible initial i) := by
        change (!(compareFlags (z.readReg64 (.gpr 9)) (z.readReg64 (.gpr 10))).z) = _
        rw [compare_zero, slotFam, candFam]
        have different : ((slot initial i).pointer != initial.readReg64 .x3) = true := bne_iff_ne.mpr member
        simp only [eligible, active, different, Bool.true_and]
        congr 1
      have target : BitVec.ofNat 64 (4 * (37 : Site).val) + (if !(eligible initial i) then 64#64 else 4#64) =
          BitVec.ofNat 64 (4 * (if eligible initial i then (38 : Site) else 53).val) := by
        cases eligible initial i <;> rfl
      have sSafe : ReadGrant initial p 8 := grant_slot (off := 80) (width := 8) entry listed (by decide)
      have cSafe : ReadGrant initial addr 8 := by
        simpa only [addr, candidateLoan, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          grant_candidate (off := 0) (width := 8) entry (by decide)
      have safe := firstSafe.append ((TraceGranted.plain entry 32).append ((TraceGranted.plain entry 33).append
        ((TraceGranted.one (caller_read_granted entry 34 sSafe)).append
          ((TraceGranted.one (caller_read_granted entry 35 cSafe)).append
            ((TraceGranted.plain entry 36).append (TraceGranted.plain entry 37))))))
      obtain ⟨jump, final⟩ := c37.condAt entry .NE 64 (!(eligible initial i)) rfl select target
      have a34 := away ⟨sitePC initial.pc 34,some (p,8),none⟩ (by simp [slotGateTrace,active,member,p])
      have a35 := away ⟨sitePC initial.pc 35,some (addr,8),none⟩ (by simp [slotGateTrace,active,member,addr])
      have a36 := away (event initial.pc 36) (by simp [slotGateTrace,active,member])
      have a37 := away (event initial.pc 37) (by simp [slotGateTrace,active,member])
      have r33 := proceed.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c33.sp) (Or.inr c34.sp) a33
      have r34 := slotRead.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c34.sp) (Or.inr c35.sp) a34
      have r35 := candRead.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c35.sp) (Or.inr c36.sp) a35
      have r36 := compare.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c36.sp) (Or.inr c37.sp) a36
      have r37 := jump.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c37.sp) (Or.inr final.sp) a37
      exact ⟨_, [⟨sitePC initial.pc 30,some (marker,1),none⟩,event initial.pc 31,event initial.pc 32,event initial.pc 33,
        ⟨sitePC initial.pc 34,some (p,8),none⟩,⟨sitePC initial.pc 35,some (addr,8),none⟩,event initial.pc 36,event initial.pc 37],
        first.append (r33.append (r34.append (r35.append (r36.append r37)))),
        final, argsU.keep (fun r lo hi => by
          have n9 : r ≠ 9#5 := by intro eq; subst r; contradiction
          have n10 : r ≠ 10#5 := by intro eq; subst r; contradiction
          change z.readReg64 (.gpr r) = _
          exact (write_other _ _ _ _ _ n10).trans (write_other _ _ _ _ _ n9)), by change 8 ≤ 8; decide, safe, by simp [slotGateTrace, active, member, marker, p, addr, event]⟩



theorem slot_prefix_nested {base outer : Address} {initial s : State} (callee : CheckedPrefix) (entry : Entry initial)
    (cursor : Cursor initial 38 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts)
    (away : ∀ e ∈ slotPrefixTrace initial i, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial (if matchesPrefix initial i then 43 else 53) t ∧ LoopArgs initial t i counts ∧
      trace.length ≤ 150 ∧ TraceGranted initial trace ∧ trace = slotPrefixTrace initial i := by
  obtain ⟨left, c39⟩ := cursor.addAt (j := 39) entry 0 22 0x58 rfl (by decide) rfl rfl
  let a := writeAt s 0 (s.readReg64 (.gpr 22) + 0x58#64) (sitePC initial.pc 39)
  obtain ⟨right, c40⟩ := c39.addAt (j := 40) entry 1 19 16 rfl (by decide) rfl rfl
  let b := writeAt a 1 (a.readReg64 (.gpr 19) + 16#64) (sitePC initial.pc 40)
  obtain ⟨bits, c41⟩ := c40.moveAt (j := 41) entry 2 26 rfl (by decide) rfl rfl
  let c := writeAt b 2 (b.readReg64 (.gpr 26)) (sitePC initial.pc 41)
  have aLeft : c.readReg64 .x0 = slotBase initial i + 0x58 := by
    change s.readReg64 (.gpr 22) + 0x58#64 = _
    rw [args.pointer]
    rfl
  have aRight : c.readReg64 .x1 = candidateBase initial + 16 := by
    change s.readReg64 (.gpr 19) + 16#64 = _
    rw [args.args.candidate]
    rfl
  have nBits : (c.readReg64 .x2).toNat = (policy initial).prefix (candidate initial) := args.bits
  have loan := slot_prefix_loan entry c41 listed aLeft aRight nBits
  let child := enterCall initial c .subnetPrefix
  have leftChild : Discv5.Requirements.PrefixEqual.ARM64.left child = slotBase initial i + 0x58 :=
    (write_other _ _ _ _ _ (by decide)).trans aLeft
  have rightChild : Discv5.Requirements.PrefixEqual.ARM64.right child = candidateBase initial + 16 :=
    (write_other _ _ _ _ _ (by decide)).trans aRight
  have bitsChild : Discv5.Requirements.PrefixEqual.ARM64.bits child = (policy initial).prefix (candidate initial) :=
    (congrArg BitVec.toNat (write_other _ _ _ _ _ (by decide))).trans nBits
  have childAway : ∀ e ∈ ([⟨sitePC initial.pc 41,none,none⟩] ++
      PrefixCall.publicEvents child.pc (Discv5.Requirements.PrefixEqual.ARM64.left child)
        (Discv5.Requirements.PrefixEqual.ARM64.right child) (Discv5.Requirements.PrefixEqual.ARM64.bits child)), e.pc ≠ outer := by
    intro e member
    apply away e
    have pcChild : child.pc = prefixTarget initial.pc := rfl
    rw [pcChild, leftChild, rightChild, bitsChild] at member
    simp only [slotPrefixTrace, List.mem_append, List.mem_cons, List.mem_singleton] at member ⊢
    rcases member with (h | h) | h <;> simp_all [event]
  obtain ⟨v, trace, run, c42, reference, high, length, safety⟩ :=
    PrefixCall.run_nested (base:=base) callee entry c41 loan childAway
  have out := reference.trans (slot_prefix_expected entry c41 listed aLeft aRight nBits)
  have zero : (v.readReg .W64 .x0 == 0#64) = !(matchesPrefix initial i) := by
    change (v.readReg64 .x0 == 0#64) = _
    rw [out]
    unfold matchesPrefix Discv5.Reference.prefixEqual
    split <;> decide
  have target : BitVec.ofNat 64 (4 * (42 : Site).val) + (if !(matchesPrefix initial i) then 44#64 else 4#64) =
      BitVec.ofNat 64 (4 * (if matchesPrefix initial i then (43 : Site) else 53).val) := by
    cases matchesPrefix initial i <;> rfl
  obtain ⟨branch, next⟩ := c42.cbzAt entry .W64 0 44 (!(matchesPrefix initial i)) rfl zero target
  have aArgs : LoopArgs initial a i counts := args.scratch 0 _ _ (by decide)
  have bArgs : LoopArgs initial b i counts := aArgs.scratch 1 _ _ (by decide)
  have cArgs : LoopArgs initial c i counts := bArgs.scratch 2 _ _ (by decide)
  have a38 := away (event initial.pc 38) (by simp [slotPrefixTrace])
  have a39 := away (event initial.pc 39) (by simp [slotPrefixTrace])
  have a40 := away (event initial.pc 40) (by simp [slotPrefixTrace])
  have a42 := away (event initial.pc 42) (by simp [slotPrefixTrace])
  have r38 := left.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c39.sp) a38
  have r39 := right.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c39.sp) (Or.inr c40.sp) a39
  have r40 := bits.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c40.sp) (Or.inr c41.sp) a40
  have r42 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c42.sp) (Or.inr next.sp) a42
  refine ⟨_, [event initial.pc 38,event initial.pc 39,event initial.pc 40] ++ trace ++ [event initial.pc 42],
    (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using r38.append (r39.append (r40.append (run.append r42)))), next,
    cArgs.keep (fun r lo hi => high r (by omega) (by intro eq; subst r; contradiction)), ?_,
    (TraceGranted.plain entry 38).append ((TraceGranted.plain entry 39).append
      ((TraceGranted.plain entry 40).append
        ((PrefixCall.trace_granted entry c41 listed aLeft aRight nBits safety).append (TraceGranted.plain entry 42)))), ?_⟩
  have childBits : Discv5.Requirements.PrefixEqual.ARM64.bits (enterCall initial c .subnetPrefix) =
      (policy initial).prefix (candidate initial) :=
    (congrArg BitVec.toNat (write_other _ _ _ _ _ (by decide))).trans nBits
  · let n := Discv5.Requirements.PrefixEqual.ARM64.bits (enterCall initial c .subnetPrefix)
    change trace.length = 1 + (8 * (n / 8) + 7 + if n % 8 = 0 then 0 else 7) at length
    have nEq : n = (policy initial).prefix (candidate initial) := childBits
    rw [nEq] at length
    have fits := entry.prefixFits
    change ((policy initial).prefix (candidate initial)) ≤ 128 at fits
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
    split at length <;> omega
  · obtain ⟨_, traceEq, _, _, viewEq⟩ := safety
    let child := enterCall initial c .subnetPrefix
    have l : Discv5.Requirements.PrefixEqual.ARM64.left child = slotBase initial i + 0x58 :=
      (write_other _ _ _ _ _ (by decide)).trans aLeft
    have r : Discv5.Requirements.PrefixEqual.ARM64.right child = candidateBase initial + 16 :=
      (write_other _ _ _ _ _ (by decide)).trans aRight
    have n : Discv5.Requirements.PrefixEqual.ARM64.bits child = (policy initial).prefix (candidate initial) :=
      (congrArg BitVec.toNat (write_other _ _ _ _ _ (by decide))).trans nBits
    have pc : child.pc = prefixTarget initial.pc := rfl
    change _ = PrefixCall.publicEvents child.pc (Discv5.Requirements.PrefixEqual.ARM64.left child)
      (Discv5.Requirements.PrefixEqual.ARM64.right child) (Discv5.Requirements.PrefixEqual.ARM64.bits child) at viewEq
    simp [slotPrefixTrace, traceEq, viewEq, pc, l, r, n, event]



theorem slot_lan_nested {base outer : Address} {initial s : State} (callee : LANCall.Checked) (entry : Entry initial)
    (cursor : Cursor initial 45 s) {i : Nat} {counts : Counts}
    (listed : i < slots) (args : LoopArgs initial s i counts) (family : (slot initial i).endpoint.family = (candidate initial).family)
    (away : ∀ e ∈ slotLANTrace initial i, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧ Cursor initial 47 t ∧
      LoopArgs initial t i counts ∧ (t.readReg64 .x0 != 0) = (slot initial i).endpoint.isLAN ∧ trace.length ≤ 35 ∧ TraceGranted initial trace ∧ trace = slotLANTrace initial i := by
  let p := slotBase initial i + 0x48#64
  obtain ⟨setup, c46⟩ := cursor.addAt (j := 46) entry 0 22 0x48 rfl (by decide) rfl rfl
  let v := writeAt s 0 (s.readReg64 (.gpr 22) + 0x48#64) (sitePC initial.pc 46)
  have pArg : v.readReg64 .x0 = p := by
    change (writeAt s 0 _ _).readReg64 (.gpr 0) = p
    rw [write_same s 0 _ _ (by decide), args.pointer]
  have pRead : (spilled initial).canRead (p + 8) 24 = true := by
    change (spilled initial).canRead (slotBase initial i + 0x48#64 + 8#64) 24 = true
    rw [BitVec.add_assoc]
    exact slot_read entry listed (off := 80) (width := 24) (by decide)
  have equal := slot_endpoint_spilled entry listed
  have sameFamily : (spilled initial).read64 (p + 8) = (candidate initial).family :=
    (congrArg Endpoint.family equal).trans family
  have validFamily : (spilled initial).read64 (p + 8) = 4 ∨ (spilled initial).read64 (p + 8) = 6 :=
    sameFamily.symm ▸ entry.candidateFamily
  have loan := LANCall.enter entry .slotLAN rfl c46 p pArg (slot_endpoint_valid entry listed) pRead validFamily
  let child := enterCall initial v .slotLAN
  have childPC : child.pc = lanTarget initial.pc := rfl
  have childEP : IPLAN.ARM64.endpoint child = p := (write_other _ _ _ _ _ (by decide)).trans pArg
  have childMem : child.mem = spilled initial := c46.mem
  have childSP : child.sp = (stack initial).base := c46.sp
  have childLink : IPLAN.ARM64.link child = sitePC initial.pc 47 := write_same _ _ _ _ (by decide)
  have view : LANCall.publicCall child =
      ⟨lanTarget initial.pc, p, (slot initial i).endpoint.family, (slot initial i).endpoint.address,
        (stack initial).base, sitePC initial.pc 47⟩ := by
    unfold LANCall.publicCall IPLAN.ARM64.family IPLAN.ARM64.address
    rw [childPC, childEP, childMem, childSP, childLink]
    exact congrArg (fun e : Endpoint => LANCall.PublicCall.mk (lanTarget initial.pc) p e.family e.address
      (stack initial).base (sitePC initial.pc 47)) equal
  have childAway : ∀ e ∈ ([⟨sitePC initial.pc 46,none,none⟩] ++ LANCall.publicEvents (LANCall.publicCall child)), e.pc ≠ outer := by
    intro e member
    apply away e
    rw [view] at member
    simp only [slotLANTrace, List.mem_append, List.mem_cons, List.mem_singleton] at member ⊢
    rcases member with (h | h) | h <;> simp_all [event, p]
  obtain ⟨t, trace, native, at47, reference, kept, length, safety⟩ :=
    LANCall.run_nested (base:=base) callee entry .slotLAN rfl c46 loan childAway
  have epReg : (enterCall initial v .slotLAN).readReg64 .x0 = p :=
    (write_other _ _ _ _ _ (by decide)).trans pArg
  have mem : (enterCall initial v .slotLAN).mem = spilled initial := c46.mem
  have raw : t.readReg64 .x0 =
      IPLAN.reference (IPLAN.ARM64.family (enterCall initial v .slotLAN))
        (IPLAN.ARM64.address (enterCall initial v .slotLAN)) := reference
  have projected : t.readReg64 .x0 =
      IPLAN.reference (slot initial i).endpoint.family (slot initial i).endpoint.address := by
    rw [raw]
    unfold IPLAN.ARM64.family IPLAN.ARM64.address IPLAN.ARM64.endpoint
    rw [mem, epReg]
    exact congrArg (fun e : Endpoint => IPLAN.reference e.family e.address) equal
  have code : (t.readReg64 .x0 != 0) = (slot initial i).endpoint.isLAN := by
    rw [projected]
    unfold Endpoint.isLAN IPLAN.reference
    split <;> split <;> decide
  have vArgs : LoopArgs initial v i counts := args.scratch 0 _ _ (by decide)
  have a45 := away (event initial.pc 45) (by simp [slotLANTrace])
  have r45 := setup.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c46.sp) a45
  refine ⟨t, [event initial.pc 45] ++ trace, (by simpa [Nat.add_comm] using r45.append native), at47, vArgs.keep (fun r lo hi => kept r lo (by intro eq; subst r; contradiction)),
    code, ?_, (TraceGranted.plain entry 45).append (LANCall.slot_trace_granted entry c46 listed pArg safety), ?_⟩
  · simp only [List.cons_append, List.nil_append, List.length_cons]
    omega
  · obtain ⟨_, traceEq, _, viewEq⟩ := safety
    let child := enterCall initial v .slotLAN
    have stackEq : child.sp = (stack initial).base := c46.sp
    have link : IPLAN.ARM64.link child = sitePC initial.pc 47 := write_same _ _ _ _ (by decide)
    have pc : child.pc = lanTarget initial.pc := rfl
    have view : LANCall.publicCall child =
        ⟨lanTarget initial.pc, p, (slot initial i).endpoint.family, (slot initial i).endpoint.address,
          (stack initial).base, sitePC initial.pc 47⟩ := by
      unfold LANCall.publicCall IPLAN.ARM64.family IPLAN.ARM64.address
      change IPLAN.ARM64.endpoint child = p at epReg
      change child.mem = spilled initial at mem
      rw [pc, epReg, mem, stackEq, link]
      exact congrArg (fun e : Endpoint => LANCall.PublicCall.mk (lanTarget initial.pc) p e.family e.address
        (stack initial).base (sitePC initial.pc 47)) equal
    change _ = LANCall.publicEvents (LANCall.publicCall child) at viewEq
    simp [slotLANTrace, traceEq, viewEq, view, event, p, CallSite.site]



theorem slot_lan_gate_nested {base outer : Address} {initial s : State} (callee : LANCall.Checked) (entry : Entry initial)
    (cursor : Cursor initial 43 s) {i : Nat} {counts : Counts}
    (listed : i < slots) (args : LoopArgs initial s i counts) (eligibleSlot : eligible initial i = true)
    (away : ∀ e ∈ slotLANGateTrace initial i, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial (if countsLAN initial i then 48 else 53) t ∧ LoopArgs initial t i counts ∧
      trace.length ≤ 38 ∧ TraceGranted initial trace ∧ trace = slotLANGateTrace initial i := by
  let p := stateBase initial + 0x828#64
  have grant := policy_lan_word entry cursor.mem
  have readSafe : ReadGrant initial p 8 := grant_policy_shift (off := 32) (width := 8) entry (by decide)
  have safe := (TraceGranted.one (caller_read_granted entry 43 readSafe)).append (TraceGranted.plain entry 44)
  obtain ⟨loaded, c44⟩ := cursor.loadWordAt (j := 44) entry 9 27 0x828#64 p rfl (by decide)
    (by rw [args.args.base]) grant.1 rfl rfl
  have a43 := away ⟨sitePC initial.pc 43,some (p,8),none⟩ (by simp [slotLANGateTrace,p])
  have a44 := away (event initial.pc 44) (by simp [slotLANGateTrace])
  have r43 := loaded.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c44.sp) a43
  let u := writeAt s 9 (s.mem.read64 p) (sitePC initial.pc 44)
  have tested : ((u.readReg .W64 (.gpr 9) == 0#64) != true) = (policy initial).limitLAN := by
    change ((u.readReg64 (.gpr 9) == 0#64) != true) = _
    rw [nonzero_test, write_same _ _ _ _ (by decide)]
    exact grant.2
  have argsU : LoopArgs initial u i counts := args.scratch 9 _ _ (by decide)
  cases config : (policy initial).limitLAN with
  | true =>
    obtain ⟨branch, next⟩ := c44.cbnzAt (j := 48) entry .W64 9 16 true rfl (tested.trans config) rfl
    have r44 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c44.sp) (Or.inr next.sp) a44
    have enabled : countsLAN initial i = true := by simp [countsLAN, config]
    rw [enabled]
    exact ⟨_, [⟨sitePC initial.pc 43,some (p,8),none⟩,event initial.pc 44], r43.append r44, next, argsU.keep (fun _ _ _ => rfl), by change 2 ≤ 38; decide, safe, by simp [slotLANGateTrace, config, p, event]⟩
  | false =>
    obtain ⟨branch, c45⟩ := c44.cbnzAt (j := 45) entry .W64 9 16 false rfl (tested.trans config) rfl
    let v := u.setPC (sitePC initial.pc 45)
    have family : (slot initial i).endpoint.family = (candidate initial).family := by
      unfold eligible at eligibleSlot
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp eligibleSlot).2
    have argsV : LoopArgs initial v i counts := argsU.keep (fun _ _ _ => rfl)
    have childAway : ∀ e ∈ slotLANTrace initial i, e.pc ≠ outer := by
      intro e member
      apply away e
      simp [slotLANGateTrace,config,member]
    obtain ⟨w, trace, lan, c47, argsW, isLocal, bound, childSafe, childTrace⟩ :=
      slot_lan_nested (base:=base) callee entry c45 listed argsV family childAway
    have flag : ((w.readReg .W64 .x0 == 0#64) != true) = !(countsLAN initial i) := by
      change ((w.readReg64 .x0 == 0#64) != true) = _
      rw [nonzero_test, isLocal]
      simp [countsLAN, config]
    have target : BitVec.ofNat 64 (4 * (47 : Site).val) + (if !(countsLAN initial i) then 24#64 else 4#64) =
        BitVec.ofNat 64 (4 * (if countsLAN initial i then (48 : Site) else 53).val) := by
      cases countsLAN initial i <;> rfl
    obtain ⟨jump, next⟩ := c47.cbnzAt entry .W64 0 24 (!(countsLAN initial i)) rfl flag target
    have a47 := away (event initial.pc 47) (by simp [slotLANGateTrace,config])
    have r44 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c44.sp) (Or.inr c45.sp) a44
    have r47 := jump.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c47.sp) (Or.inr next.sp) a47
    refine ⟨_, [⟨sitePC initial.pc 43,some (p,8),none⟩,event initial.pc 44] ++ trace ++ [event initial.pc 47],
      (by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r43.append (r44.append (lan.append r47))), next, argsW.keep (fun _ _ _ => rfl), ?_, safe.append (childSafe.append (TraceGranted.plain entry 47)), by simp [slotLANGateTrace, config, p, event, childTrace]⟩
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
    omega



theorem slot_round_nested {base outer : Address} {initial s : State} (lan : LANCall.Checked) (pre : CheckedPrefix) (entry : Entry initial)
    (start : Cursor initial 30 s) {i : Nat} {counts : Counts} (listed : i < slots) (args : LoopArgs initial s i counts)
    (away : ∀ e ∈ slotRoundTrace initial i, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial (if i + 1 < slots then 30 else 56) t ∧ LoopArgs initial t (i + 1) (nextCounts initial i counts) ∧
      trace.length ≤ 204 ∧ TraceGranted initial trace ∧ trace = slotRoundTrace initial i := by
  have gateAway : ∀ e ∈ slotGateTrace initial i, e.pc ≠ outer := by
    intro e member; apply away e; simp [slotRoundTrace,member]
  have advanceAway : ∀ e ∈ advanceTrace initial, e.pc ≠ outer := by
    intro e member; apply away e; simp [slotRoundTrace,member]
  obtain ⟨u, head, tested, atGate, argsU, headBound, headSafe, headEq⟩ := slot_gate_nested (base:=base) entry start listed args gateAway
  by_cases worth : eligible initial i = true
  · have c38 : Cursor initial 38 u := by simpa only [worth, if_true] using atGate
    have prefixAway : ∀ e ∈ slotPrefixTrace initial i, e.pc ≠ outer := by
      intro e member; apply away e; simp [slotRoundTrace,worth,member]
    obtain ⟨v, mid, prefixDone, prefixGate, argsV, midBound, midSafe, midEq⟩ := slot_prefix_nested (base:=base) pre entry c38 listed argsU prefixAway
    by_cases prefixMatch : matchesPrefix initial i = true
    · have c43 : Cursor initial 43 v := by simpa only [prefixMatch, if_true] using prefixGate
      have lanAway : ∀ e ∈ slotLANGateTrace initial i, e.pc ≠ outer := by
        intro e member; apply away e; simp [slotRoundTrace,worth,prefixMatch,member]
      obtain ⟨w, tail, lanDone, lanGate, argsW, tailBound, tailSafe, tailEq⟩ := slot_lan_gate_nested (base:=base) lan entry c43 listed argsV worth lanAway
      by_cases counted : countsLAN initial i = true
      · have c48 : Cursor initial 48 w := by simpa only [counted, if_true] using lanGate
        have countAway : ∀ e ∈ countTrace initial i, e.pc ≠ outer := by
          intro e member; apply away e; simp [slotRoundTrace,worth,prefixMatch,counted,member]
        obtain ⟨x, cnt, increment, c53, argsX, cntBound, cntSafe, cntEq⟩ := count_nested (base:=base) entry c48 listed argsW countAway
        obtain ⟨t, steps, next, final, argsT, len, nextSafe, nextEqTrace⟩ := advance_nested (base:=base) entry c53 argsX listed advanceAway
        have nextEq : nextCounts initial i counts = (counts.1 + 1, counts.2 + (if inBucket initial i then 1 else 0)) := by
          unfold nextCounts countSlot
          rw [match_factors, worth, prefixMatch, counted]
          rfl
        refine ⟨t, head ++ (mid ++ (tail ++ (cnt ++ steps))), (by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tested.append (prefixDone.append (lanDone.append (increment.append next)))), final,
          nextEq.symm ▸ argsT, ?_,
          headSafe.append (midSafe.append (tailSafe.append (cntSafe.append nextSafe))),
          by simp [slotRoundTrace, worth, prefixMatch, counted, headEq, midEq, tailEq, cntEq, nextEqTrace, List.append_assoc]⟩
        simp only [List.length_append]
        omega
      · have c53 : Cursor initial 53 w := by simpa only [counted, Bool.false_eq_true, if_false] using lanGate
        obtain ⟨t, steps, next, final, argsT, len, nextSafe, nextEqTrace⟩ := advance_nested (base:=base) entry c53 argsW listed advanceAway
        have remain : nextCounts initial i counts = counts := by
          simp only [nextCounts, countSlot, match_factors, worth, prefixMatch, counted, Bool.true_and, Bool.false_eq_true, if_false]
        refine ⟨t, head ++ (mid ++ (tail ++ steps)), (by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tested.append (prefixDone.append (lanDone.append next))), final, remain.symm ▸ argsT, ?_, headSafe.append (midSafe.append (tailSafe.append nextSafe)),
          by simp [slotRoundTrace, worth, prefixMatch, counted, headEq, midEq, tailEq, nextEqTrace, List.append_assoc]⟩
        simp only [List.length_append]
        omega
    · have c53 : Cursor initial 53 v := by simpa only [prefixMatch, Bool.false_eq_true, if_false] using prefixGate
      obtain ⟨t, steps, next, final, argsT, len, nextSafe, nextEqTrace⟩ := advance_nested (base:=base) entry c53 argsV listed advanceAway
      have remain : nextCounts initial i counts = counts := by
        simp only [nextCounts, countSlot, match_factors, worth, prefixMatch, Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false]
      refine ⟨t, head ++ (mid ++ steps), (by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tested.append (prefixDone.append next)), final, remain.symm ▸ argsT, ?_, headSafe.append (midSafe.append nextSafe),
        by simp [slotRoundTrace, worth, prefixMatch, headEq, midEq, nextEqTrace, List.append_assoc]⟩
      simp only [List.length_append]
      omega
  · have exit : Cursor initial 53 u := by simpa only [worth, Bool.false_eq_true, if_false] using atGate
    obtain ⟨t, steps, next, final, argsT, len, nextSafe, nextEqTrace⟩ := advance_nested (base:=base) entry exit argsU listed advanceAway
    have remain : nextCounts initial i counts = counts := by
      have inactive : eligible initial i = false := Bool.eq_false_iff.mpr worth
      simp only [nextCounts, countSlot, match_factors, inactive, Bool.false_and, Bool.false_eq_true, if_false]
    refine ⟨t, head ++ steps, (by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tested.append next), final, remain.symm ▸ argsT, ?_, headSafe.append nextSafe,
      by simp [slotRoundTrace, worth, headEq, nextEqTrace]⟩
    simp only [List.length_append]
    omega



theorem scan_loop_nested {base outer : Address} {initial : State} (lan : LANCall.Checked) (pre : CheckedPrefix) (entry : Entry initial)
    (remaining : Nat) {s : State} {i : Nat} {counts : Counts}
    (listed : i < slots) (fuel : remaining + i + 1 = slots)
    (cursor : Cursor initial 30 s) (args : LoopArgs initial s i counts)
    (away : ∀ e ∈ scanTrace initial i (remaining + 1), e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial 56 t ∧ LoopArgs initial t slots (slotFold initial i counts) ∧
      trace.length ≤ 204 * (remaining + 1) ∧ TraceGranted initial trace ∧
      trace = scanTrace initial i (remaining + 1) := by
  induction remaining generalizing i s counts with
  | zero =>
    have headAway : ∀ e ∈ slotRoundTrace initial i, e.pc ≠ outer := by
      intro e member; apply away e; simp [scanTrace,member]
    obtain ⟨t, trace, walked, next, a, bound, safe, seen⟩ := slot_round_nested (base:=base) lan pre entry cursor listed args headAway
    have exit : ¬ i + 1 < slots := by omega
    have finished : i + 1 = slots := by omega
    have c56 : Cursor initial 56 t := by simpa only [if_neg exit] using next
    have a := (show i + 1 = slots from finished) ▸ a
    rw [slotFold_step _ _ listed, finished, slotFold_done]
    exact ⟨t, trace, walked, c56, a, bound, safe, by simp [scanTrace, seen]⟩
  | succ n ih =>
    have headAway : ∀ e ∈ slotRoundTrace initial i, e.pc ≠ outer := by
      intro e member; apply away e; simp [scanTrace,member]
    have tailAway : ∀ e ∈ scanTrace initial (i+1) (n+1), e.pc ≠ outer := by
      intro e member; apply away e
      change e ∈ slotRoundTrace initial i ++ scanTrace initial (i+1) (n+1)
      exact List.mem_append_right _ member
    obtain ⟨u, first, prefixRun, next, a, bound, safe, seen⟩ := slot_round_nested (base:=base) lan pre entry cursor listed args headAway
    have enough : i + 1 < slots := by omega
    have nextFuel : n + (i + 1) + 1 = slots := by omega
    have loop : Cursor initial 30 u := by simpa only [if_pos enough] using next
    obtain ⟨t, tail, suffix, endCursor, final, tailBound, tailSafe, tailSeen⟩ := ih enough nextFuel loop a tailAway
    rw [slotFold_step _ _ listed]
    refine ⟨t, first ++ tail, (by simpa [List.length_append] using prefixRun.append suffix), endCursor, final, ?_, safe.append tailSafe, by simp [scanTrace, seen, tailSeen]⟩
    rw [List.length_append]
    omega



theorem limit_branch_nested {base outer : Address} {initial s : State} (entry : Entry initial)
    {check cmp branch yes no : Site} (cursor : Cursor initial check s)
    (usedReg : BitVec 5) (used : Nat) (lim : Address)
    (value : s.readReg64 (.gpr 9) = lim)
    (usage : s.readReg64 (.gpr usedReg) = BitVec.ofNat 64 used)
    (bound : used < 2^64) (skip fail : Address)
    (cbzCode : instructions[check.val]! = .cbz .W64 false (.gpr 9) skip)
    (cmpCode : instructions[cmp.val]! = .addSubShift .W64 .SUBS .xzr (.gpr usedReg) (.gpr 9) .LSL 0)
    (branchCode : instructions[branch.val]! = .bCond .CS fail)
    (skipMatches : BitVec.ofNat 64 (4 * check.val) + skip = BitVec.ofNat 64 (4 * yes.val))
    (cmpMatches : BitVec.ofNat 64 (4 * check.val) + 4#64 = BitVec.ofNat 64 (4 * cmp.val))
    (branchMatches : BitVec.ofNat 64 (4 * cmp.val) + 4#64 = BitVec.ofNat 64 (4 * branch.val))
    (failed : BitVec.ofNat 64 (4 * branch.val) + fail = BitVec.ofNat 64 (4 * no.val))
    (passed : BitVec.ofNat 64 (4 * branch.val) + 4#64 = BitVec.ofNat 64 (4 * yes.val))
    (away : ∀ e ∈ limitBranchTrace initial lim check cmp branch, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial (if allows lim used then yes else no) t ∧
      (∀ r : Reg, t.readReg64 r = s.readReg64 r) ∧ trace.length ≤ 3 ∧ TraceGranted initial trace ∧ trace = limitBranchTrace initial lim check cmp branch := by
  have oneSafe := TraceGranted.one (plain_granted entry check)
  have allSafe := oneSafe.append ((TraceGranted.one (plain_granted entry cmp)).append
    (TraceGranted.one (plain_granted entry branch)))
  have aCheck := away (event initial.pc check) (by simp [limitBranchTrace])
  by_cases zero : lim = 0#64
  · have test : (s.readReg .W64 (.gpr 9) == 0#64) = true := by
      change (s.readReg64 (.gpr 9) == 0#64) = true
      rw [value, zero]
      rfl
    obtain ⟨skipRun, done⟩ := cursor.cbzAt (j := yes) entry .W64 9 skip true cbzCode test skipMatches
    have retired := skipRun.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr cursor.sp) (Or.inr done.sp) aCheck
    have allowed : allows lim used = true := by simp [allows, zero]
    rw [allowed]
    exact ⟨_, [event initial.pc check], retired, done, fun _ => rfl, by change 1 ≤ 3; decide, oneSafe, by simp [limitBranchTrace, zero, event]⟩
  · have test : (s.readReg .W64 (.gpr 9) == 0#64) = false := by
      change (s.readReg64 (.gpr 9) == 0#64) = false
      rw [value]
      exact beq_eq_false_iff_ne.mpr zero
    obtain ⟨skipRun, cCmp⟩ := cursor.cbzAt (j := cmp) entry .W64 9 skip false cbzCode test cmpMatches
    obtain ⟨cmpRun, cBranch⟩ := cCmp.compareAt (j := branch) entry (.gpr usedReg) (.gpr 9) cmpCode branchMatches
    have aCmp := away (event initial.pc cmp) (by simp [limitBranchTrace,zero])
    have aBranch := away (event initial.pc branch) (by simp [limitBranchTrace,zero])
    have rCheck := skipRun.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr cursor.sp) (Or.inr cCmp.sp) aCheck
    have rCmp := cmpRun.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr cCmp.sp) (Or.inr cBranch.sp) aCmp
    let u := s.setPC (sitePC initial.pc cmp)
    let v := (u.setPState (Discv5.Model.Closer.ARM64.compareFlags (u.readReg64 (.gpr usedReg))
      (u.readReg64 (.gpr 9)))).setPC (sitePC initial.pc branch)
    have carry : ConditionHolds .CS v.pstate = decide (lim.toNat ≤ used) := by
      change (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr usedReg)) (s.readReg64 (.gpr 9))).c = _
      rw [Discv5.Model.Closer.ARM64.compare_carry, value, usage, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    by_cases enough : used < lim.toNat
    · have notReached : ¬ lim.toNat ≤ used := by omega
      rw [decide_eq_false notReached] at carry
      obtain ⟨finalRun, next⟩ := cBranch.condAt (j := yes) entry .CS fail false branchCode carry passed
      have rBranch := finalRun.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr cBranch.sp) (Or.inr next.sp) aBranch
      have allowed : allows lim used = true := by simp [allows, enough]
      rw [allowed]
      exact ⟨_, [event initial.pc check,event initial.pc cmp,event initial.pc branch], rCheck.append (rCmp.append rBranch), next, fun _ => rfl, by change 3 ≤ 3; decide, allSafe, by simp [limitBranchTrace, zero, event]⟩
    · have reached : lim.toNat ≤ used := by omega
      rw [decide_eq_true reached] at carry
      obtain ⟨finalRun, next⟩ := cBranch.condAt (j := no) entry .CS fail true branchCode carry failed
      have rBranch := finalRun.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr cBranch.sp) (Or.inr next.sp) aBranch
      have allowed : allows lim used = false := by simp [allows, zero, enough]
      rw [allowed]
      exact ⟨_, [event initial.pc check,event initial.pc cmp,event initial.pc branch], rCheck.append (rCmp.append rBranch), next, fun _ => rfl, by change 3 ≤ 3; decide, allSafe, by simp [limitBranchTrace, zero, event]⟩



theorem result_gates_nested {base outer : Address} {initial s : State} (entry : Entry initial) (cursor : Cursor initial 56 s)
    (args : LoopArgs initial s slots counts) (tableBound : counts.1 ≤ slots) (bucketBound : counts.2 ≤ slots)
    (away : ∀ e ∈ gatesTrace initial counts, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧ Restored initial t ∧
      t.readReg64 .x0 = (if within (policy initial) counts then 1 else 0) ∧ trace.length ≤ 17 ∧ TraceGranted initial trace ∧ trace = gatesTrace initial counts := by
  have tFit : counts.1 < 2^64 := by unfold slots at tableBound; omega
  have bFit : counts.2 < 2^64 := by unfold slots at bucketBound; omega
  obtain ⟨zero, c57⟩ := cursor.constantAt (j := 57) entry 0 0 rfl (by decide) rfl rfl
  let u := writeAt s 0 0 (sitePC initial.pc 57)
  have argU : Arguments initial u := args.args.write_scratch 0 _ _ (by decide)
  let p := stateBase initial + 0x810#64
  have grant := policy_load entry c57.mem 8 (by decide)
  have same : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = p := by rw [BitVec.add_assoc]; rfl
  change u.mem.canRead (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) 8 = true ∧
    u.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) =
      initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) at grant
  rw [same] at grant
  obtain ⟨tableRead, c58⟩ := c57.loadWordAt (j := 58) entry 9 27 0x810#64 p rfl (by decide)
    (by change u.readReg64 (.gpr 27) + 0x810#64 = p; rw [argU.base]) grant.1 rfl rfl
  let v := writeAt u 9 (u.mem.read64 p) (sitePC initial.pc 58)
  have lim : v.readReg64 (.gpr 9) = (policy initial).tableLimit :=
    (write_same _ _ _ _ (by decide)).trans grant.2
  have use : v.readReg64 (.gpr 24) = BitVec.ofNat 64 counts.1 := args.tableCount
  have a56 := away (event initial.pc 56) (by simp [gatesTrace])
  have a57 := away ⟨sitePC initial.pc 57,some (p,8),none⟩ (by simp [gatesTrace,p])
  have tableAway : ∀ e ∈ limitBranchTrace initial (policy initial).tableLimit 58 59 60, e.pc ≠ outer := by
    intro e member; apply away e; simp [gatesTrace,member]
  have finishAway : ∀ e ∈ finishTrace initial, e.pc ≠ outer := by
    intro e member; apply away e; simp [gatesTrace,member]
  have r56 := zero.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c57.sp) a56
  have r57 := tableRead.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c57.sp) (Or.inr c58.sp) a57
  obtain ⟨w, tableTrace, tested, atGate, rwRegs, tl, tableSafe, tableEq⟩ :=
    limit_branch_nested (base:=base) (yes := 61) (no := 66) (cmp := 59) (branch := 60) entry c58 24 counts.1
      (policy initial).tableLimit lim use tFit 12 24 rfl rfl rfl rfl rfl rfl rfl rfl tableAway
  have first := r56.append (r57.append tested)
  have pSafe : ReadGrant initial p 8 := grant_policy_shift (off := 8) (width := 8) entry (by decide)
  have firstSafe := (TraceGranted.one (plain_granted entry 56)).append
    ((TraceGranted.one (caller_read_granted entry 57 pSafe)).append tableSafe)
  have pEq : p = stateBase initial + 0x810#64 := rfl
  cases table : allows (policy initial).tableLimit counts.1 with
  | false =>
    have c66 : Cursor initial 66 w := by simpa only [table, Bool.false_eq_true, if_false] using atGate
    obtain ⟨t, tail, returned, value⟩ := finish entry c66
    have actual := tail.toRetires (base:=base) finishAway
    have built := finish_nested (base:=base) entry c66 finishAway
    have eq := retires_same_length built.toRetires actual
    have rest : NestedRetires base outer initial.sp (finishTrace initial).length w t := by rw [← eq]; exact built
    have ret : t.readReg64 .x0 = 0 := value.trans ((rwRegs .x0).trans rfl)
    have no : within (policy initial) counts = false := by
      change (allows (policy initial).tableLimit counts.1 && allows (policy initial).bucketLimit counts.2) = false
      rw [table]
      rfl
    refine ⟨t, [event initial.pc 56,⟨sitePC initial.pc 57,some (p,8),none⟩] ++ tableTrace ++ finishTrace initial, (by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using first.append rest), returned, by simpa [no] using ret, ?_, (by simpa [List.append_assoc] using firstSafe.append (finish_granted entry)), by simp [gatesTrace, table, tableEq, p, event]⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    have fixed : (finishTrace initial).length = 7 := rfl
    omega
  | true =>
    have c61 : Cursor initial 61 w := by simpa only [table, if_true] using atGate
    let p := stateBase initial + 0x808#64
    have read := policy_load entry c61.mem 0 (by decide)
    change w.mem.canRead (p + 0#64) 8 = true ∧ w.mem.read64 (p + 0#64) =
      initial.mem.read64 (p + 0#64) at read
    rw [BitVec.add_zero] at read
    have baseReg : w.readReg64 (.gpr 27) = stateBase initial := (rwRegs _).trans args.args.base
    obtain ⟨bucketRead, c62⟩ := c61.loadWordAt (j := 62) entry 9 27 0x808#64 p rfl (by decide)
      (by rw [baseReg]) read.1 rfl rfl
    let x := writeAt w 9 (w.mem.read64 p) (sitePC initial.pc 62)
    have lim : x.readReg64 (.gpr 9) = (policy initial).bucketLimit :=
      (write_same _ _ _ _ (by decide)).trans read.2
    have use : x.readReg64 (.gpr 25) = BitVec.ofNat 64 counts.2  := by
      change w.readReg64 (.gpr 25) = _
      exact (rwRegs (.gpr 25)).trans (show v.readReg64 (.gpr 25) = _ from args.bucketCount)
    have a61 := away ⟨sitePC initial.pc 61,some (p,8),none⟩ (by simp [gatesTrace,table,p])
    have bucketAway : ∀ e ∈ limitBranchTrace initial (policy initial).bucketLimit 62 63 64, e.pc ≠ outer := by
      intro e member; apply away e; simp [gatesTrace,table,member]
    have r61 := bucketRead.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c61.sp) (Or.inr c62.sp) a61
    obtain ⟨y, bucketTrace, tested, last, ryRegs, bl, bucketSafe, bucketEq⟩ :=
      limit_branch_nested (base:=base) (yes := 65) (no := 66) (cmp := 63) (branch := 64) entry c62 25 counts.2
        (policy initial).bucketLimit lim use bFit 12 8 rfl rfl rfl rfl rfl rfl rfl rfl bucketAway
    have gate := first.append (r61.append tested)
    have pSafe : ReadGrant initial p 8 := by
      simpa only [p, show 0x808#64 + BitVec.ofNat 64 0 = 0x808#64 from rfl] using
        grant_policy_shift (off := 0) (width := 8) entry (by decide)
    have gateSafe := firstSafe.append ((TraceGranted.one (caller_read_granted entry 61 pSafe)).append bucketSafe)
    have inside : within (policy initial) counts = allows (policy initial).bucketLimit counts.2 := by
      change (allows (policy initial).tableLimit counts.1 && allows (policy initial).bucketLimit counts.2) = _
      rw [table]
      rfl
    cases bucket : allows (policy initial).bucketLimit counts.2 with
    | false =>
      have c66 : Cursor initial 66 y := by simpa only [bucket, Bool.false_eq_true, if_false] using last
      obtain ⟨t, tail, returned, value⟩ := finish entry c66
      have actual := tail.toRetires (base:=base) finishAway
      have built := finish_nested (base:=base) entry c66 finishAway
      have eq := retires_same_length built.toRetires actual
      have rest : NestedRetires base outer initial.sp (finishTrace initial).length y t := by rw [← eq]; exact built
      have ret : t.readReg64 .x0 = 0 := value.trans ((ryRegs .x0).trans ((rwRegs .x0).trans rfl))
      refine ⟨t, ([event initial.pc 56,⟨sitePC initial.pc 57,some (stateBase initial + 0x810#64,8),none⟩] ++ tableTrace) ++ ([⟨sitePC initial.pc 61,some (p,8),none⟩] ++ bucketTrace) ++ finishTrace initial, (by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using gate.append rest), returned, by simpa [inside, bucket] using ret, ?_, (by simpa [List.append_assoc] using gateSafe.append (finish_granted entry)), by
        simp [gatesTrace, table, tableEq, bucket, bucketEq, pEq, p, event, List.append_assoc]⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      have fixed : (finishTrace initial).length = 7 := rfl
      omega
    | true =>
      have c65 : Cursor initial 65 y := by simpa only [bucket, if_true] using last
      obtain ⟨one, c66⟩ := c65.constantAt (j := 66) entry 0 1 (by decide) (by decide) rfl rfl
      obtain ⟨t, tail, returned, ret⟩ := finish entry c66
      have actual := tail.toRetires (base:=base) finishAway
      have built := finish_nested (base:=base) entry c66 finishAway
      have eq := retires_same_length built.toRetires actual
      have rest : NestedRetires base outer initial.sp (finishTrace initial).length (writeAt y 0 1 (sitePC initial.pc 66)) t := by rw [← eq]; exact built
      have a65 := away (event initial.pc 65) (by simp [gatesTrace,table,bucket])
      have r65 := one.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
        (Or.inr c65.sp) (Or.inr c66.sp) a65
      have value : t.readReg64 .x0 = 1 := ret.trans (write_same _ _ _ _ (by decide))
      refine ⟨t, ([event initial.pc 56,⟨sitePC initial.pc 57,some (stateBase initial + 0x810#64,8),none⟩] ++ tableTrace) ++ ([⟨sitePC initial.pc 61,some (p,8),none⟩] ++ bucketTrace) ++ ([event initial.pc 65] ++ finishTrace initial), (by simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using gate.append (r65.append rest)), returned, by simpa [inside, bucket] using value, ?_,
        (by simpa [List.append_assoc] using gateSafe.append ((TraceGranted.one (plain_granted entry 65)).append (finish_granted entry))), by
          simp [gatesTrace, table, tableEq, bucket, bucketEq, pEq, p, event, List.append_assoc]⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      have fixed : (finishTrace initial).length = 7 := rfl
      omega



theorem active_completed_nested {base outer : Address} {initial final : State} {events : List Access}
    (lan : LANCall.Checked) (pre : CheckedPrefix) (entry : Entry initial)
    (checked : VerifiedRun initial final events)
    (disabled : limitsDisabled initial = false) (subnet : bypassLAN initial = false)
    (away : ∀ e ∈ events, e.pc ≠ outer) :
    NestedRetires base outer initial.sp events.length initial final := by
  have traceEq := checked.observations
  have prepAway : ∀ e ∈ prepareTrace initial, e.pc ≠ outer := by
    intro e member; apply away e; rw [traceEq]; simp [callTrace,disabled,subnet,member]
  have limitsAway : ∀ e ∈ limitsTrace initial, e.pc ≠ outer := by
    intro e member; apply away e; rw [traceEq]; simp [callTrace,disabled,subnet,member]
  have lanAway : ∀ e ∈ lanTrace initial, e.pc ≠ outer := by
    intro e member; apply away e; rw [traceEq]; simp [callTrace,disabled,subnet,member]
  have policyAway : ∀ e ∈ policyTrace initial, e.pc ≠ outer := by
    intro e member; apply away e; rw [traceEq]; simp [callTrace,disabled,subnet,member]
  have startAway : ∀ e ∈ startTrace initial, e.pc ≠ outer := by
    intro e member; apply away e; rw [traceEq]; simp [callTrace,disabled,subnet,member]
  have scanAway : ∀ e ∈ scanTrace initial 0 (slots-1+1), e.pc ≠ outer := by
    intro e member; apply away e; rw [traceEq]
    have len : slots - 1 + 1 = slots := by decide
    rw [len] at member
    simp [callTrace,disabled,subnet,member]
  have gateAway : ∀ e ∈ gatesTrace initial (slotFold initial 0 (0,0)), e.pc ≠ outer := by
    intro e member; apply away e; rw [traceEq]; simp [callTrace,disabled,subnet,member]
  obtain ⟨head, prep, c12, args⟩ := prepare_nested (base:=base) entry prepAway
  obtain ⟨current, guard, atGate, currentArgs⟩ := limits_nested (base:=base) entry c12 args limitsAway
  have c16 : Cursor initial 16 current := by simpa [disabled] using atGate
  obtain ⟨v, lanEvents, lanRun, onLAN, lanArgs, _, _, lanSeen⟩ := candidate_nested (base:=base) lan entry c16 currentArgs lanAway
  have c21 : Cursor initial 21 v := by simpa [subnet] using onLAN
  obtain ⟨w, bitEvents, policyRun, c26, policyArgs, bits, _, _, policySeen⟩ := policy_nested (base:=base) entry c21 lanArgs policyAway
  obtain ⟨x, configured, c30, loopArgs⟩ := start_nested (base:=base) entry c26 policyArgs bits startAway
  obtain ⟨y, scanEvents, scanned, c56, scanArgs, _, _, scanSeen⟩ :=
    scan_loop_nested (base:=base) lan pre entry (slots-1) (by decide : 0 < slots) (by decide) c30 loopArgs scanAway
  have bound := foldl_bounds (policy initial) (candidate initial) (initial.readReg64 .x2) (initial.readReg64 .x3)
    (slotList initial) (0,0) (by decide)
  have listLength : (slotList initial).length = slots := by simp [slotList]
  have a : (slotFold initial 0 (0,0)).1 ≤ slots := by
    have first := bound.1
    rwa [listLength,Nat.zero_add] at first
  have b : (slotFold initial 0 (0,0)).2 ≤ slots := Nat.le_trans bound.2 a
  obtain ⟨t, gateEvents, finished, _, _, _, _, gateSeen⟩ := result_gates_nested (base:=base) entry c56 scanArgs a b gateAway
  have constructed := prep.append (guard.append (lanRun.append (policyRun.append (configured.append (scanned.append finished)))))
  have slotEq : slots - 1 + 1 = slots := by decide
  rw [slotEq] at scanSeen
  have run : NestedRetires base outer initial.sp events.length initial t := by
    rw [traceEq]
    simp only [callTrace,disabled,subnet,if_false,List.length_append]
    rw [← lanSeen,← policySeen,← scanSeen,← gateSeen]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using constructed
  have actual := checked.replay.toRetires (base:=base) away
  have same := retires_same_length run.toRetires actual
  rw [← same]
  exact run


theorem completed_nested_retires {base outer : Address} {s t : State} {events : List Access}
    (entry : Entry s) (completed : Completed s t events)
    (away : ∀ e ∈ events, e.pc ≠ outer) : NestedRetires base outer s.sp events.length s t := by
  cases disabled : limitsDisabled s with
  | true => exact disabled_completed_nested (base:=base) entry completed disabled away
  | false =>
    cases subnet : bypassLAN s with
    | true => exact bypass_completed_nested (base:=base) entry completed disabled subnet away
    | false =>
      exact active_completed_nested (base:=base) _root_.ARM64.discv5_ip_lan.equal
        _root_.ARM64.discv5_prefix_equal.equal entry (checked_return entry completed.1 completed.2) disabled subnet away

end Discv5.IPFits.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem fits_child_prefix_sp {s v t u : State} {site : Site}
    {events : List Discv5.IPFits.ARM64.Access} {n : Nat}
    (entry : Entry s enr) (setup : FitsSetup s v enr site)
    (completed : Discv5.IPFits.ARM64.Completed v t events)
    (away : ∀ e ∈ events, e.pc ≠ continuation s)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n v u)
    (bound : n ≤ events.length) :
    u.sp = privateSP s ∨ u.sp = (stack s).base := by
  have whole := Discv5.IPFits.ARM64.completed_nested_retires (base:=s.pc) (fits_entry entry setup) completed away
  have within := whole.prefix_sp segment bound
  unfold NestedSP at within
  rw [child_stack_base setup.sp, setup.sp] at within
  exact within

end Discv5.NodeAdd.ARM64
