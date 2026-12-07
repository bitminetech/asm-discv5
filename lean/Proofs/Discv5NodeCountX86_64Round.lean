import Proofs.Discv5NodeCountX86_64Replay
import Proofs.Discv5NodeCount

namespace Discv5.Model.NodeCount.X86_64

open X86 Discv5.Baseline Discv5.Reference.NodeCount

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

structure RoundRegs (s : Cpu) (table bucket kind : Address) (i : Nat) (acc : Result) : Prop where
  index : s.regs.r8 = slotAddress table i
  remaining : s.regs.r9 = BitVec.ofNat 64 (slots - i)
  tally : s.regs.rax = BitVec.ofNat 64 acc.count
  free : s.regs.r10 = resultAddress table acc.free
  oldest : s.regs.r11 = resultAddress table acc.oldest
  bucketReg : s.regs.rsi = bucket
  kindReg : s.regs.rdx = kind

def noReads (base : Address) (sites : List (Fin 31)) : List Observation :=
  sites.map (fun site => (sitePC base site, none))

def scanBodyTrace (base table : Address) (data : Nat → Slot)
    (bucket kind : Address) (i : Nat) (acc : Result) : List Observation :=
  let slot := data i
  let here := slotAddress table i
  [(sitePC base 6, some (.input (here + 104) 1))] ++ noReads base [7, 8] ++
  (if slot.marker = 0#8 then
    noReads base (if acc.free.isSome then [9, 10] else [9, 10, 11, 12])
  else
    noReads base [13, 14] ++
    (if slot.marker.zeroExtend 64 = kind then
      [(sitePC base 15, some (.input (here + 105) 1))] ++ noReads base [16, 17] ++
      (if slot.bucket.zeroExtend 64 = bucket then
        noReads base [18, 19, 20] ++
        (match acc.oldest with
         | none => noReads base [24]
         | some old =>
            [(sitePC base 21, some (.input (here + 120) 8)),
             (sitePC base 22, some (.input (slotAddress table old + 120) 8))] ++
              noReads base (if slot.added.ult (data old).added then [23, 24] else [23]))
      else [])
    else []))

private theorem low_marker_zero (marker : BitVec 8) :
    ((marker.zeroExtend 64).truncate 32 = 0#32) ↔ marker = 0#8 := by
  constructor
  · intro h
    have zero := congrArg BitVec.toNat h
    apply BitVec.eq_of_toNat_eq
    have inside := marker.isLt
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at zero ⊢
    omega
  · intro h
    rw [h]
    decide

set_option linter.unusedSimpArgs false in
theorem scan_body {base table bucket kind : Address} {i : Nat} {acc : Result} {s : Cpu}
    (start : Cursor base 6 s) (regs : RoundRegs s table bucket kind i acc)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true)
    (freeNonzero : ∀ old, acc.free = some old → slotAddress table old ≠ 0#64)
    (oldNonzero : ∀ old, acc.oldest = some old → slotAddress table old ≠ 0#64) :
    let data := slotAt s.mem table
    ∃ t, FramedReplay base s (scanBodyTrace base table data bucket kind i acc) t ∧
      Cursor base 25 t ∧ RoundRegs t table bucket kind i (update data bucket kind acc i) ∧
        t.regs.rsp = s.regs.rsp := by
  dsimp only
  let here := slotAddress table i
  let data := slotAt s.mem table
  change ∃ t, FramedReplay base s (scanBodyTrace base table data bucket kind i acc) t ∧
      Cursor base 25 t ∧ RoundRegs t table bucket kind i (update data bucket kind acc i) ∧
        t.regs.rsp = s.regs.rsp
  have index : s.regs.r8 = here := regs.index
  let t6 := retire 6 s
  have e6 := site6 s start.live
  have c6 : Cursor base 7 t6 := start.forward e6 (next := 7) rfl
  have h6 := at_observation start e6.frame (show observe (instructionAt 6) s = (s.rip, some (.input (s.regs.r8 + 104#64) 1)) from (observe6 s))
  have r6 : t6.regs = _ := e6.registers
  have markerValue : t6.regs.rcx = (data i).marker.zeroExtend 64 := by
    rw [r6, index]
    rfl
  rw [index] at h6
  let t7 := retire 7 t6
  have e7 := site7 t6 c6.live
  have c7 : Cursor base 8 t7 := c6.forward e7.1 (next := 8) rfl
  have h7 := at_observation c6 e7.1.frame rfl
  have r7 : t7.regs = _ := e7.1.registers
  have b8 := branch8 c7 canonicalSites
  simp only [Cc.eval, (show t7.flags.zf = decide (t6.regs.rcx.truncate 32 = 0#32) from e7.2), markerValue, low_marker_zero] at b8
  by_cases free : (data i).marker = 0#8
  · simp only [free, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at b8
    let t8 := retire 8 t7
    have h8 := b8.1
    have r8 : t8.regs = t7.regs := b8.2.2
    let t9 := retire 9 t8
    have e9 := site9 t8 b8.2.1.live
    have c9 : Cursor base 10 t9 := b8.2.1.forward e9.1 (next := 10) rfl
    have h9 := at_observation b8.2.1 e9.1.frame rfl
    have r9 : t9.regs = _ := e9.1.registers
    have b10 := branch10 c9 canonicalSites
    have freeReg : t8.regs.r10 = resultAddress table acc.free := by
      rw [r8, r7, r6]
      exact regs.free
    have flag : t9.flags.zf = decide (resultAddress table acc.free = 0#64) := by
      change (retire 9 t8).flags.zf = _
      rw [e9.2, freeReg]
    simp only [Cc.eval, flag] at b10
    cases first : acc.free with
    | none =>
      simp only [first, resultAddress, decide_true, Bool.not_true, Bool.false_eq_true,
        if_false] at b10
      let t10 := retire 10 (retire 9 t8)
      have h10 := b10.1
      have r10 : t10.regs = t9.regs := b10.2.2
      let t11 := retire 11 t10
      have e11 := site11 t10 b10.2.1.live
      have c11 : Cursor base 12 t11 := b10.2.1.forward e11 (next := 12) rfl
      have h11 := at_observation b10.2.1 e11.frame rfl
      have r11 : t11.regs = _ := e11.registers
      have b12 := jump12 c11 canonicalSites
      have h12 := b12.1
      have r12 : (retire 12 t11).regs = t11.regs := b12.2.2
      refine ⟨_, ?_, b12.2.1, ?_, ?_⟩
      · simpa [scanBodyTrace, here, noReads, free, first] using
          h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12))))))
      all_goals (try constructor) <;>
   (try rw [r12]) <;>
   (try rw [r11]) <;>
   (try rw [r10]) <;>
   (try rw [r9]) <;>
   (try rw [r8]) <;>
   (try rw [r7]) <;>
   (try rw [r6]) <;>
   simp only [update, free, first, if_true, if_false,
            Option.orElse, resultAddress] <;>
          first | rfl | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg |
            simpa only [resultAddress, *] using regs.free |
            simpa only [resultAddress, *] using regs.oldest |
            rw [regs.tally, BitVec.ofNat_add]; rfl
    | some old =>
      have nonzero := freeNonzero old first
      simp only [first, resultAddress, nonzero, decide_false, Bool.not_false, if_true] at b10
      have h10 := b10.1
      have r10 : (retire 10 t9).regs = t9.regs := b10.2.2
      refine ⟨_, ?_, b10.2.1, ?_, ?_⟩
      · simpa [scanBodyTrace, here, noReads, free, first] using
          h6.trans (h7.trans (h8.trans (h9.trans (h10))))
      all_goals (try constructor) <;>
   (try rw [r10]) <;>
   (try rw [r9]) <;>
   (try rw [r8]) <;>
   (try rw [r7]) <;>
   (try rw [r6]) <;>
   simp only [update, free, first, if_true, if_false,
            Option.orElse, resultAddress] <;>
          first | rfl | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg |
            simpa only [resultAddress, *] using regs.free |
            simpa only [resultAddress, *] using regs.oldest |
            rw [regs.tally, BitVec.ofNat_add]; rfl
  · simp only [free, decide_false, Bool.not_false, if_true] at b8
    let t8 := retire 8 t7
    have h8 := b8.1
    have r8 : t8.regs = t7.regs := b8.2.2
    let t13 := retire 13 t8
    have e13 := site13 t8 b8.2.1.live
    have c13 : Cursor base 14 t13 := b8.2.1.forward e13.1 (next := 14) rfl
    have h13 := at_observation b8.2.1 e13.1.frame rfl
    have r13 : t13.regs = _ := e13.1.registers
    have b14 := branch14 c13 canonicalSites
    have compareMarker : t8.regs.rcx = (data i).marker.zeroExtend 64 := by
      rw [r8, r7]
      exact markerValue
    have kindReg : t8.regs.rdx = kind := by
      rw [r8, r7, r6]
      exact regs.kindReg
    have flag : t13.flags.zf = decide ((data i).marker.zeroExtend 64 = kind) := by
      change (retire 13 t8).flags.zf = _
      rw [e13.2, compareMarker, kindReg]
    simp only [Cc.eval, flag] at b14
    by_cases label : (data i).marker.zeroExtend 64 = kind
    · simp only [label, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at b14
      let t14 := retire 14 t13
      have h14 := b14.1
      have r14 : (retire 14 t13).regs = t13.regs := b14.2.2
      have hm : t14.mem = s.mem :=
        (h6.trans (h7.trans (h8.trans (h13.trans h14)))).kept.memory
      have hIndex : t14.regs.r8 = here := by
        rw [r14, r13, r8, r7, r6]
        exact regs.index
      let t15 := retire 15 t14
      have e15 := site15 t14 b14.2.1.live
      have c15 : Cursor base 16 t15 := b14.2.1.forward e15 (next := 16) rfl
      have h15 := at_observation b14.2.1 e15.frame (show observe (instructionAt 15) t14 = (t14.rip, some (.input (t14.regs.r8 + 105#64) 1)) from (observe15 t14))
      have r15 : t15.regs = _ := e15.registers
      rw [hIndex] at h15
      have bucketValue : t15.regs.rcx = (data i).bucket.zeroExtend 64 := by
        rw [r15, hm, hIndex]
        rfl
      let t16 := retire 16 t15
      have e16 := site16 t15 c15.live
      have c16 : Cursor base 17 t16 := c15.forward e16.1 (next := 17) rfl
      have h16 := at_observation c15 e16.1.frame rfl
      have r16 : t16.regs = _ := e16.1.registers
      have b17 := branch17 c16 canonicalSites
      have bucketReg : t15.regs.rsi = bucket := by
        rw [r15, r14, r13, r8, r7, r6]
        exact regs.bucketReg
      have flag : t16.flags.zf = decide ((data i).bucket.zeroExtend 64 = bucket) := by
        change (retire 16 t15).flags.zf = _
        rw [e16.2, bucketValue, bucketReg]
      simp only [Cc.eval, flag] at b17
      by_cases target : (data i).bucket.zeroExtend 64 = bucket
      · simp only [target, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at b17
        let t17 := retire 17 t16
        have h17 := b17.1
        have r17 : (retire 17 t16).regs = t16.regs := b17.2.2
        have selected : qualifies bucket kind (data i) = true := by simp [qualifies, free, label, target]
        let t18 := retire 18 t17
        have e18 := site18 t17 b17.2.1.live
        have c18 : Cursor base 19 t18 := b17.2.1.forward e18 (next := 19) rfl
        have h18 := at_observation b17.2.1 e18.frame rfl
        have r18 : t18.regs = _ := e18.registers
        let t19 := retire 19 t18
        have e19 := site19 t18 c18.live
        have c19 : Cursor base 20 t19 := c18.forward e19.1 (next := 20) rfl
        have h19 := at_observation c18 e19.1.frame rfl
        have r19 : t19.regs = _ := e19.1.registers
        have b20 := branch20 c19 canonicalSites
        have oldReg : t18.regs.r11 = resultAddress table acc.oldest := by
          rw [r18, r17, r16, r15, r14, r13, r8, r7, r6]
          exact regs.oldest
        have flag : t19.flags.zf = decide (resultAddress table acc.oldest = 0#64) := by
          change (retire 19 t18).flags.zf = _
          rw [e19.2, oldReg]
        simp only [Cc.eval, flag] at b20
        cases earlier : acc.oldest with
        | none =>
          simp only [earlier, resultAddress, decide_true, if_true] at b20
          let t20 := retire 20 t19
          have h20 := b20.1
          have r20 : t20.regs = t19.regs := b20.2.2
          let t24 := retire 24 t20
          have e24 := site24 t20 b20.2.1.live
          have c24 : Cursor base 25 t24 := b20.2.1.forward e24 (next := 25) rfl
          have h24 := at_observation b20.2.1 e24.frame rfl
          have r24 : t24.regs = _ := e24.registers
          refine ⟨_, ?_, c24, ?_, ?_⟩
          · simpa [scanBodyTrace, here, noReads, free, selected, earlier, label, target] using
              h6.trans (h7.trans (h8.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h24)))))))))))
          all_goals (try constructor) <;>
   (try rw [r24]) <;>
   (try rw [r20]) <;>
   (try rw [r19]) <;>
   (try rw [r18]) <;>
   (try rw [r17]) <;>
   (try rw [r16]) <;>
   (try rw [r15]) <;>
   (try rw [r14]) <;>
   (try rw [r13]) <;>
   (try rw [r8]) <;>
   (try rw [r7]) <;>
   (try rw [r6]) <;>
   simp only [update, free, selected, earlier, if_true, if_false,
                Option.orElse, resultAddress] <;>
              first | rfl | exact regs.index | exact regs.remaining | exact regs.tally |
                exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg |
                simpa only [resultAddress, *] using regs.free |
                simpa only [resultAddress, *] using regs.oldest |
                rw [regs.tally, BitVec.ofNat_add]; rfl
        | some old =>
          have nonzero := oldNonzero old earlier
          simp only [earlier, resultAddress, nonzero, decide_false, Bool.false_eq_true, if_false] at b20
          let t20 := retire 20 t19
          have h20 := b20.1
          have r20 : t20.regs = t19.regs := b20.2.2
          have mm : t20.mem = s.mem :=
            (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans h20))))).kept.memory.trans hm
          have oldIndex : t20.regs.r11 = slotAddress table old := by
            rw [r20, r19, r18, r17, r16, r15, r14, r13, r8, r7, r6]
            exact regs.oldest.trans (congrArg (resultAddress table) earlier)
          have newIndex : t20.regs.r8 = here := by
            rw [r20, r19, r18, r17, r16, r15]
            exact hIndex
          let t21 := retire 21 t20
          have e21 := site21 t20 b20.2.1.live
          have c21 : Cursor base 22 t21 := b20.2.1.forward e21 (next := 22) rfl
          have h21 := at_observation b20.2.1 e21.frame (show observe (instructionAt 21) t20 = (t20.rip, some (.input (t20.regs.r8 + 120#64) 8)) from (observe21 t20))
          have r21 : t21.regs = _ := e21.registers
          rw [newIndex] at h21
          have newAge : t21.regs.rcx = (data i).added := by
            rw [r21, newIndex, mm]
            rfl
          let t22 := retire 22 t21
          have e22 := site22 t21 c21.live
          have c22 : Cursor base 23 t22 := c21.forward e22.1 (next := 23) rfl
          have h22 := at_observation c21 e22.1.frame (show observe (instructionAt 22) t21 = (t21.rip, some (.input (t21.regs.r11 + 120#64) 8)) from (observe22 t21))
          have r22 : t22.regs = _ := e22.1.registers
          have oldIndex' : t21.regs.r11 = slotAddress table old := by
            rw [r21]
            exact oldIndex
          rw [oldIndex'] at h22
          have oldAge : t21.mem.readSize .q (t21.regs.r11 + 120#64) = (data old).added := by
            rw [oldIndex', e21.frame.memory, mm]
            rfl
          have b23 := branch23 c22 canonicalSites
          have flag : t22.flags.cf = (data i).added.ult (data old).added := by
            change (retire 22 t21).flags.cf = _
            rw [e22.2, newAge]
            exact congrArg (BitVec.ult (data i).added) oldAge
          simp only [Cc.eval, flag] at b23
          cases choose : (data i).added.ult (data old).added with
          | true =>
            simp only [choose, Bool.not_true, Bool.false_eq_true, if_false] at b23
            let t23 := retire 23 t22
            have h23 := b23.1
            have r23 : t23.regs = t22.regs := b23.2.2
            let t24 := retire 24 t23
            have e24 := site24 t23 b23.2.1.live
            have c24 : Cursor base 25 t24 := b23.2.1.forward e24 (next := 25) rfl
            have h24 := at_observation b23.2.1 e24.frame rfl
            have r24 : t24.regs = _ := e24.registers
            refine ⟨_, ?_, c24, ?_, ?_⟩
            · simpa [scanBodyTrace, here, noReads, free, selected, earlier, choose, label, target] using
                h6.trans (h7.trans (h8.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24))))))))))))))
            all_goals (try constructor) <;>
   (try rw [r24]) <;>
   (try rw [r23]) <;>
   (try rw [r22]) <;>
   (try rw [r21]) <;>
   (try rw [r20]) <;>
   (try rw [r19]) <;>
   (try rw [r18]) <;>
   (try rw [r17]) <;>
   (try rw [r16]) <;>
   (try rw [r15]) <;>
   (try rw [r14]) <;>
   (try rw [r13]) <;>
   (try rw [r8]) <;>
   (try rw [r7]) <;>
   (try rw [r6]) <;>
   simp only [update, free, selected, earlier, choose, if_true, if_false,
                  Option.orElse, resultAddress] <;>
                first | rfl | exact regs.index | exact regs.remaining | exact regs.tally |
                  exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg |
                  simpa only [resultAddress, *] using regs.free |
                  simpa only [resultAddress, *] using regs.oldest |
                  rw [regs.tally, BitVec.ofNat_add]; rfl
          | false =>
            simp only [choose, Bool.not_false, if_true] at b23
            have h23 := b23.1
            have r23 : (retire 23 t22).regs = t22.regs := b23.2.2
            refine ⟨_, ?_, b23.2.1, ?_, ?_⟩
            · simpa [scanBodyTrace, here, noReads, free, selected, earlier, choose, label, target] using
                h6.trans (h7.trans (h8.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23)))))))))))))
            all_goals (try constructor) <;>
   (try rw [r23]) <;>
   (try rw [r22]) <;>
   (try rw [r21]) <;>
   (try rw [r20]) <;>
   (try rw [r19]) <;>
   (try rw [r18]) <;>
   (try rw [r17]) <;>
   (try rw [r16]) <;>
   (try rw [r15]) <;>
   (try rw [r14]) <;>
   (try rw [r13]) <;>
   (try rw [r8]) <;>
   (try rw [r7]) <;>
   (try rw [r6]) <;>
   simp only [update, free, selected, earlier, choose, if_true, if_false,
                  Option.orElse, resultAddress] <;>
                first | rfl | exact regs.index | exact regs.remaining | exact regs.tally |
                  exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg |
                  simpa only [resultAddress, *] using regs.free |
                  simpa only [resultAddress, *] using regs.oldest |
                  rw [regs.tally, BitVec.ofNat_add]; rfl
      · have excluded : qualifies bucket kind (data i) = false := by simp [qualifies, free, label, target]
        simp only [target, decide_false, Bool.not_false, if_true] at b17
        have h17 := b17.1
        have r17 : (retire 17 t16).regs = t16.regs := b17.2.2
        refine ⟨_, ?_, b17.2.1, ?_, ?_⟩
        · simpa [scanBodyTrace, here, noReads, free, excluded, label, target] using
            h6.trans (h7.trans (h8.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17)))))))
        all_goals (try constructor) <;>
   (try rw [r17]) <;>
   (try rw [r16]) <;>
   (try rw [r15]) <;>
   (try rw [r14]) <;>
   (try rw [r13]) <;>
   (try rw [r8]) <;>
   (try rw [r7]) <;>
   (try rw [r6]) <;>
   simp only [update, free, excluded, if_true, if_false,
              Option.orElse, resultAddress] <;>
            first | rfl | exact regs.index | exact regs.remaining | exact regs.tally |
              exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg |
              simpa only [resultAddress, *] using regs.free |
              simpa only [resultAddress, *] using regs.oldest |
              rw [regs.tally, BitVec.ofNat_add]; rfl
    · have excluded : qualifies bucket kind (data i) = false := by simp [qualifies, free, label]
      simp only [label, decide_false, Bool.not_false, if_true] at b14
      have h14 := b14.1
      have r14 : (retire 14 t13).regs = t13.regs := b14.2.2
      refine ⟨_, ?_, b14.2.1, ?_, ?_⟩
      · simpa [scanBodyTrace, here, noReads, free, excluded, label] using
          h6.trans (h7.trans (h8.trans (h13.trans (h14))))
      all_goals (try constructor) <;>
   (try rw [r14]) <;>
   (try rw [r13]) <;>
   (try rw [r8]) <;>
   (try rw [r7]) <;>
   (try rw [r6]) <;>
   simp only [update, free, excluded, if_true, if_false,
            Option.orElse, resultAddress] <;>
          first | rfl | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg |
            simpa only [resultAddress, *] using regs.free |
            simpa only [resultAddress, *] using regs.oldest |
            rw [regs.tally, BitVec.ofNat_add]; rfl
end Discv5.Model.NodeCount.X86_64
