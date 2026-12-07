import Proofs.Discv5MsgFieldX86_64Replay
import Proofs.Discv5MsgField

namespace Discv5.Model.MsgField.X86_64

open X86 Discv5.Baseline Discv5.Reference.MsgField

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def noReads (base : Address) (sites : List (Fin 16)) : List Observation :=
  sites.map (fun site => (sitePC base site, none))

def startTrace (s : Cpu) : List Observation :=
  [(sitePC s.rip 0, none), (sitePC s.rip 1, some (.input (header s + 8#64) 8)),
   (sitePC s.rip 2, some (.input (tableBase s + 24#64) 8)), (sitePC s.rip 3, none)]

def loopTrace (base table stack : Address) (i : Nat) : List Nat → Nat → List Observation
  | [], _ => noReads base [4, 5, 14] ++ [(sitePC base 15, some (.returnWord stack))]
  | _ :: _, 0 => noReads base [4, 5, 6, 7, 8, 9, 10] ++ [(sitePC base 15, some (.returnWord stack))]
  | width :: tail, k+1 => noReads base [4, 5, 6, 7, 8, 9, 10, 11] ++
      [(sitePC base 12, some (.input (recordAddress table i + 24#64) 8))] ++
      noReads base [13] ++ loopTrace base table stack (i+width) tail k

structure LoopRegs (s : Cpu) (table : Address) (total index k : Nat) : Prop where
  tableReg : s.regs.r8 = table
  limit : s.regs.r9 = BitVec.ofNat 64 total
  record : s.regs.rcx = BitVec.ofNat 64 index
  wanted : s.regs.rsi = BitVec.ofNat 64 k

theorem prologue {s : Cpu} (start : Cursor s.rip 0 s) (total : Nat)
    (rootCount : subtreeCount s.mem (tableBase s) 0 = BitVec.ofNat 64 total) :
    ∃ t, FramedReplay s.rip s (startTrace s) t ∧ Cursor s.rip 4 t ∧
      LoopRegs t (tableBase s) total 1 s.regs.rsi.toNat ∧ t.regs.rsp = s.regs.rsp := by
  let t0 := retire 0 s
  have e0 := site0 s start.live
  have c0 : Cursor s.rip 1 t0 := start.forward e0 rfl
  have h0 := at_observation start e0.frame rfl
  have r0 : t0.regs = _ := e0.registers
  let t1 := retire 1 t0
  have e1 := site1 t0 c0.live
  have c1 : Cursor s.rip 2 t1 := c0.forward e1 rfl
  have h1 := at_observation c0 e1.frame (observe1 t0)
  have r1 : t1.regs = _ := e1.registers
  let t2 := retire 2 t1
  have e2 := site2 t1 c1.live
  have c2 : Cursor s.rip 3 t2 := c1.forward e2 rfl
  have h2 := at_observation c1 e2.frame (observe2 t1)
  have r2 : t2.regs = _ := e2.registers
  let t3 := retire 3 t2
  have e3 := site3 t2 c2.live
  have c3 : Cursor s.rip 4 t3 := c2.forward e3 rfl
  have h3 := at_observation c2 e3.frame rfl
  have r3 : t3.regs = _ := e3.registers
  have headerEq : t0.regs.r8 = header s := by
    rw [r0]
    rfl
  have tableEq : t1.regs.r8 = tableBase s := by
    rw [r1]
    change t0.regs.r8 + t0.mem.readSize .q (t0.regs.r8 + 8#64) = _
    rw [headerEq, e0.frame.memory]
    rfl
  have root : t2.regs.r9 = BitVec.ofNat 64 total := by
    rw [r2]
    change t1.mem.readSize .q (t1.regs.r8 + 24#64) = _
    rw [tableEq, e1.frame.memory, e0.frame.memory]
    simpa [subtreeCount, recordAddress] using rootCount
  rw [headerEq] at h1
  rw [tableEq] at h2
  refine ⟨_, h0.trans (h1.trans (h2.trans h3)), c3, ?_, ?_⟩
  · constructor
    · rw [r3, r2]
      exact tableEq
    · rw [r3]
      exact root
    · rw [r3]
    · rw [r3, r2, r1, r0]
      exact (show BitVec.ofNat 64 s.regs.rsi.toNat = s.regs.rsi by simp).symm
  · rw [r3, r2, r1, r0]

private theorem select_compare {i total : Nat} (iBound : i < 2^64) (totalBound : total < 2^64) :
    (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 total) = decide (i < total) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt iBound, Nat.mod_eq_of_lt totalBound]

set_option linter.unusedSimpArgs false in
theorem walk {base table : Address} {total : Nat} {memory : Mem}
    (spans : List Nat) (i k : Nat) (within : i + spans.sum = total)
    (bounded : total ≤ capacity) (indexBound : k < 2^64)
    (positive : ∀ n ∈ spans, 0 < n)
    (encoded : EncodedTail (subtreeCount memory table) i spans) {s : Cpu}
    (start : Cursor base 4 s) (mem : s.mem = memory) (regs : LoopRegs s table total i k)
    (canonicalSites : ∀ site : Fin 16, canonical (sitePC base site) = true)
    (safeReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, FramedReplay base s (loopTrace base table s.regs.rsp i spans k) t ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = ((select i spans k).map (recordAddress table)).getD 0 := by
  induction spans generalizing i k s with
  | nil =>
    have done : i = total := by simpa using within
    let t4 := retire 4 s
    have e4 := site4 s start.live
    have c4 : Cursor base 5 t4 := start.forward e4.1 rfl
    have h4 := at_observation start e4.1.frame rfl
    have r4 : t4.regs = _ := e4.1.registers
    have flag : t4.flags.cf = false := by
      change (retire 4 s).flags.cf = _
      rw [e4.2, regs.record, regs.limit, done]
      simp [BitVec.ult]
    have b5 := branch5 c4 canonicalSites
    simp only [Cc.eval, flag, Bool.not_false, if_true, if_false, Bool.false_eq_true] at b5
    let t5 := retire 5 t4
    have h5 := b5.1
    have r5 : t5.regs = t4.regs := b5.2.2
    have c5 : Cursor base 14 t5 := b5.2.1
    let t14 := retire 14 t5
    have e14 := site14 t5 c5.live
    have c14 : Cursor base 15 t14 := c5.forward e14 rfl
    have h14 := at_observation c5 e14.frame rfl
    have r14 : t14.regs = _ := e14.registers
    have stackEq : t14.regs.rsp = s.regs.rsp := by rw [r14, r5, r4]
    have prefixRun := h4.trans (h5.trans h14)
    have sameMem := prefixRun.kept.memory
    have ret := return_effect t14 c14.live (by rwa [stackEq, sameMem])
    have ret' : Effect t14 (retire 15 t14) { t14.regs with rsp := t14.regs.rsp + 8 }
        (t14.mem.readSize .q t14.regs.rsp) := ret
    have h15 := at_observation c14 ret'.frame (expected := some (.returnWord t14.regs.rsp)) rfl
    rw [stackEq] at h15
    refine ⟨retire 15 t14, ?_, ?_, ?_, ?_⟩
    · simpa [loopTrace, noReads] using prefixRun.trans h15
    · rw [ret'.pc, stackEq, sameMem]
    · rw [ret'.registers]
      exact congrArg (fun a : Address => a + 8#64) stackEq
    · rw [ret'.registers]
      simp [r14, select]
  | cons width tail ih =>
    have widthPositive := positive width List.mem_cons_self
    have inside : i < total := by simp only [List.sum_cons] at within; omega
    have totalBound : total < 2^64 := by unfold capacity at bounded; omega
    have iBound : i < 2^64 := by omega
    let t4 := retire 4 s
    have e4 := site4 s start.live
    have c4 : Cursor base 5 t4 := start.forward e4.1 rfl
    have h4 := at_observation start e4.1.frame rfl
    have r4 : t4.regs = _ := e4.1.registers
    have flag : t4.flags.cf = true := by
      change (retire 4 s).flags.cf = _
      rw [e4.2, regs.record, regs.limit, select_compare iBound totalBound]
      exact decide_eq_true inside
    have b5 := branch5 c4 canonicalSites
    simp only [Cc.eval, flag, Bool.not_true, if_true, if_false, Bool.false_eq_true] at b5
    let t5 := retire 5 t4
    have h5 := b5.1
    have r5 : t5.regs = t4.regs := b5.2.2
    have c5 : Cursor base 6 t5 := b5.2.1
    let t6 := retire 6 t5
    have e6 := site6 t5 c5.live
    have c6 : Cursor base 7 t6 := c5.forward e6 rfl
    have h6 := at_observation c5 e6.frame rfl
    have r6 : t6.regs = _ := e6.registers
    let t7 := retire 7 t6
    have e7 := site7 t6 c6.live
    have c7 : Cursor base 8 t7 := c6.forward e7 rfl
    have h7 := at_observation c6 e7.frame rfl
    have r7 : t7.regs = _ := e7.registers
    let t8 := retire 8 t7
    have e8 := site8 t7 c7.live
    have c8 : Cursor base 9 t8 := c7.forward e8 rfl
    have h8 := at_observation c7 e8.frame rfl
    have r8 : t8.regs = _ := e8.registers
    let t9 := retire 9 t8
    have e9 := site9 t8 c8.live
    have c9 : Cursor base 10 t9 := c8.forward e9.1 rfl
    have h9 := at_observation c8 e9.1.frame rfl
    have r9 : t9.regs = _ := e9.1.registers
    have address : t8.regs.rax = recordAddress table i := by
      rw [r8, r7, r6, r5, r4]
      change (s.regs.rcx <<< 5) + s.regs.r8 = _
      rw [regs.record, regs.tableReg, BitVec.add_comm]
      exact addr_exact table i
    have index : t8.regs.rsi = BitVec.ofNat 64 k := by
      rw [r8, r7, r6, r5, r4]
      exact regs.wanted
    have zero : t9.flags.zf = decide (BitVec.ofNat 64 k = 0#64) := by
      change (retire 9 t8).flags.zf = _
      rw [e9.2, index]
    have b10 := branch10 c9 canonicalSites
    simp only [Cc.eval, zero] at b10
    cases k with
    | zero =>
      simp only [decide_true, if_true] at b10
      let t10 := retire 10 t9
      have c10 : Cursor base 15 t10 := b10.2.1
      have h10 := b10.1
      have r10 : t10.regs = t9.regs := b10.2.2
      have address : t10.regs.rax = recordAddress table i := by rw [r10, r9]; exact address
      have stackEq : t10.regs.rsp = s.regs.rsp := by rw [r10, r9, r8, r7, r6, r5, r4]
      have prefixRun := h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans h10)))))
      have sameMem := prefixRun.kept.memory
      have ret := return_effect t10 c10.live (by rwa [stackEq, sameMem])
      have ret' : Effect t10 (retire 15 t10) { t10.regs with rsp := t10.regs.rsp + 8 }
          (t10.mem.readSize .q t10.regs.rsp) := ret
      have h15 := at_observation c10 ret'.frame (expected := some (.returnWord t10.regs.rsp)) rfl
      rw [stackEq] at h15
      refine ⟨retire 15 t10, ?_, ?_, ?_, ?_⟩
      · simpa [loopTrace, noReads] using prefixRun.trans h15
      · rw [ret'.pc, stackEq, sameMem]
      · rw [ret'.registers]
        exact congrArg (fun a : Address => a + 8#64) stackEq
      · rw [ret'.registers]
        simpa [select] using address
    | succ k =>
      have nonzero : BitVec.ofNat 64 (k+1) ≠ 0#64 := by
        intro eq
        have v := congrArg BitVec.toNat eq
        change (k+1) % 2^64 = 0 at v
        rw [Nat.mod_eq_of_lt indexBound] at v
        omega
      simp only [nonzero, decide_false, Bool.false_eq_true, if_false] at b10
      let t10 := retire 10 t9
      have c10 : Cursor base 11 t10 := b10.2.1
      have h10 := b10.1
      have r10 : t10.regs = t9.regs := b10.2.2
      let t11 := retire 11 t10
      have e11 := site11 t10 c10.live
      have c11 : Cursor base 12 t11 := c10.forward e11 rfl
      have h11 := at_observation c10 e11.frame rfl
      have r11 : t11.regs = _ := e11.registers
      let t12 := retire 12 t11
      have e12 := site12 t11 c11.live
      have c12 : Cursor base 13 t12 := c11.forward e12 rfl
      have h12 := at_observation c11 e12.frame (observe12 t11)
      have r12 : t12.regs = _ := e12.registers
      have b13 := jump13 c12 canonicalSites
      let t13 := retire 13 t12
      have c13 : Cursor base 4 t13 := b13.2.1
      have h13 := b13.1
      have r13 : t13.regs = t12.regs := b13.2.2
      have addr11 : t11.regs.rax = recordAddress table i := by rw [r11, r10, r9]; exact address
      rw [addr11] at h12
      have partialRun := h4.trans (h5.trans (h6.trans (h7.trans (h8.trans
        (h9.trans (h10.trans h11))))))
      have byteMem : t11.mem = memory := partialRun.kept.memory.trans mem
      have run := partialRun.trans (h12.trans h13)
      have stackEq : t13.regs.rsp = s.regs.rsp := by
        rw [r13, r12, r11, r10, r9, r8, r7, r6, r5, r4]
      have sameMem := run.kept.memory
      have nextRegs : LoopRegs t13 table total (i+width) k := by
        constructor <;> rw [r13, r12]
        · rw [r11, r10, r9, r8, r7, r6, r5, r4]
          exact regs.tableReg
        · rw [r11, r10, r9, r8, r7, r6, r5, r4]
          exact regs.limit
        · change t11.regs.rcx + t11.mem.readSize .q (t11.regs.rax + 24#64) = _
          rw [addr11, byteMem, show memory.readSize .q (recordAddress table i + 24#64) =
            BitVec.ofNat 64 width from encoded.1, r11, r10, r9, r8, r7, r6, r5, r4]
          change s.regs.rcx + BitVec.ofNat 64 width = _
          rw [regs.record]
          exact advance_exact i width
        · rw [r11, r10, r9, r8, r7, r6, r5, r4]
          change s.regs.rsi - 1#64 = _
          rw [regs.wanted]
          exact dec_exact (k+1) (by omega)
      have tailCount : i + width + tail.sum = total := by simpa [Nat.add_assoc] using within
      have canonicalReturn : canonical (t13.mem.readSize .q t13.regs.rsp) = true := by
        rw [sameMem, stackEq]
        exact safeReturn
      obtain ⟨final, suffix, returned, stack, value⟩ := ih (i+width) k tailCount (by omega)
        (fun n found => positive n (List.mem_cons_of_mem _ found)) encoded.2 c13
        (sameMem.trans mem) nextRegs canonicalReturn
      rw [stackEq] at suffix returned stack
      rw [sameMem] at returned
      exact ⟨final, run.trans suffix, returned, stack, value⟩

end Discv5.Model.MsgField.X86_64
