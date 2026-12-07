import Proofs.Discv5NodeCountX86_64Round

namespace Discv5.Model.NodeCount.X86_64

open X86 Discv5.Baseline Discv5.Reference.NodeCount

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def bucketInput (s : Cpu) : Address := s.regs.rsi
def kindInput (s : Cpu) : Address := s.regs.rdx
def scratchRead (s : Cpu) : Address := s.regs.rdi + 8

def startTrace (s : Cpu) : List Observation :=
  (sitePC s.rip 0, some (.input (scratchRead s) 8)) :: noReads s.rip [1, 2, 3, 4, 5]

def endTrace (base stack : Address) : List Observation :=
  noReads base [28, 29] ++ [(sitePC base 30, some (.returnWord stack))]

theorem prologue {s : Cpu} (start : Cursor s.rip 0 s) :
    ∃ t, FramedReplay s.rip s (startTrace s) t ∧ Cursor s.rip 6 t ∧
      RoundRegs t (tableBase s) (bucketInput s) (kindInput s) 0 {} ∧ t.regs.rsp = s.regs.rsp := by
  let t0 := retire 0 s
  have e0 := site0 s start.live
  have c0 : Cursor s.rip 1 t0 := start.forward e0 rfl
  have h0 := at_observation start e0.frame (observe0 s)
  have r0 : t0.regs = _ := e0.registers
  let t1 := retire 1 t0
  have e1 := site1 t0 c0.live
  have c1 : Cursor s.rip 2 t1 := c0.forward e1 rfl
  have h1 := at_observation c0 e1.frame rfl
  have r1 : t1.regs = _ := e1.registers
  let t2 := retire 2 t1
  have e2 := site2 t1 c1.live
  have c2 : Cursor s.rip 3 t2 := c1.forward e2 rfl
  have h2 := at_observation c1 e2.frame rfl
  have r2 : t2.regs = _ := e2.registers
  let t3 := retire 3 t2
  have e3 := site3 t2 c2.live
  have c3 : Cursor s.rip 4 t3 := c2.forward e3 rfl
  have h3 := at_observation c2 e3.frame rfl
  have r3 : t3.regs = _ := e3.registers
  let t4 := retire 4 t3
  have e4 := site4 t3 c3.live
  have c4 : Cursor s.rip 5 t4 := c3.forward e4 rfl
  have h4 := at_observation c3 e4.frame rfl
  have r4 : t4.regs = _ := e4.registers
  let t5 := retire 5 t4
  have e5 := site5 t4 c4.live
  have c5 : Cursor s.rip 6 t5 := c4.forward e5 rfl
  have h5 := at_observation c4 e5.frame rfl
  have r5 : t5.regs = _ := e5.registers
  refine ⟨t5, h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5)))), c5, ?_, ?_⟩
  · constructor <;> simp only [r5, r4, r3, r2, r1, r0] <;> try rfl
    simp only [slotAddress, tableBase, Nat.mul_zero, BitVec.add_zero]
  · rw [r5, r4, r3, r2, r1, r0]

theorem slot_advance (table : Address) (i : Nat) :
    slotAddress table i + 448#64 = slotAddress table (i + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem remaining_sub (i : Nat) (inside : i < slots) :
    BitVec.ofNat 64 (slots - i) - 1#64 = BitVec.ofNat 64 (slots - (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  unfold slots at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem remaining_last (i : Nat) (inside : i < slots) :
    BitVec.ofNat 64 (slots - i) = 1#64 ↔ i + 1 = slots := by
  unfold slots at *
  constructor
  · intro eq
    have reduced := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at reduced
    omega
  · intro last
    have a : 442 - i = 1 := by omega
    rw [a]

def nextSite (i : Nat) : Fin 31 := if i + 1 = slots then 28 else 6

theorem advanceRound {base table bucket kind : Address} {i : Nat} {acc : Result} {s : Cpu}
    (start : Cursor base 25 s) (regs : RoundRegs s table bucket kind i acc) (inside : i < slots)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    ∃ t, FramedReplay base s (noReads base [25, 26, 27]) t ∧
      Cursor base (nextSite i) t ∧ RoundRegs t table bucket kind (i + 1) acc ∧
      t.regs.rsp = s.regs.rsp := by
  let t25 := retire 25 s
  have e25 := site25 s start.live
  have c25 : Cursor base 26 t25 := start.forward e25 rfl
  have h25 := at_observation start e25.frame rfl
  have r25 : t25.regs = _ := e25.registers
  let t26 := retire 26 t25
  have e26 := site26 t25 c25.live
  have c26 : Cursor base 27 t26 := c25.forward e26 rfl
  have h26 := at_observation c25 e26.frame rfl
  have r26 : t26.regs = _ := e26.registers
  have flag : t26.flags.zf = decide (i + 1 = slots) := by
    change (retire 26 t25).flags.zf = _
    rw [site26_zf t25 c25.live, r25]
    change decide (s.regs.r9 = 1#64) = _
    rw [regs.remaining]
    simp only [remaining_last i inside]
  have b27 := branch27 c26 canonicalSites
  have dst : (if Cc.ne.eval t26.flags then (6 : Fin 31) else 28) = nextSite i := by
    simp only [Cc.eval, flag, nextSite]
    by_cases last : i + 1 = slots <;> simp [last]
  simp only [dst] at b27
  have r27 : (retire 27 t26).regs = t26.regs := b27.2.2
  refine ⟨_, h25.trans (h26.trans b27.1), b27.2.1, ?_, ?_⟩
  · constructor <;> simp only [r27, r26, r25]
    · rw [regs.index]
      exact slot_advance table i
    · rw [regs.remaining]
      exact remaining_sub i inside
    · exact regs.tally
    · exact regs.free
    · exact regs.oldest
    · exact regs.bucketReg
    · exact regs.kindReg
  · rw [r27, r26, r25]

theorem free_index {data : Nat → Slot} {bucket kind : Address} {i old : Nat}
    (h : (scanSlots data bucket kind i).free = some old) : old < i := by
  rw [prefix_free] at h
  exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem oldest_index {data : Nat → Slot} {bucket kind : Address} {i old : Nat}
    (h : (scanSlots data bucket kind i).oldest = some old) : old < i := by
  have spec := prefix_oldest data bucket kind i
  rw [h] at spec
  exact spec.1

def roundTrace (base table : Address) (data : Nat → Slot) (bucket kind : Address) (i : Nat) :=
  scanBodyTrace base table data bucket kind i (scanSlots data bucket kind i) ++
    noReads base [25, 26, 27]

def scanTrace (base table : Address) (data : Nat → Slot) (bucket kind : Address) (i fuel : Nat) :
    List Observation :=
  match fuel with
  | 0 => []
  | fuel + 1 => roundTrace base table data bucket kind i ++
      scanTrace base table data bucket kind (i + 1) fuel

theorem scan_to_end {base table bucket kind : Address} {memory : Mem} {s : Cpu}
    (i fuel : Nat) (sum : i + fuel = slots)
    (start : Cursor base (if fuel = 0 then 28 else 6) s) (mem : s.mem = memory)
    (nonzero : ∀ i < slots, slotAddress table i ≠ 0#64)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true)
    (regs : RoundRegs s table bucket kind i (scanSlots (slotAt memory table) bucket kind i)) :
    ∃ t, FramedReplay base s (scanTrace base table (slotAt memory table) bucket kind i fuel) t ∧
      Cursor base 28 t ∧ RoundRegs t table bucket kind slots (count (slotAt memory table) bucket kind) ∧
      t.regs.rsp = s.regs.rsp := by
  induction fuel generalizing i s with
  | zero =>
    have final : i = slots := by omega
    subst i
    exact ⟨s, .done s, start, regs, rfl⟩
  | succ fuel ih =>
    have inside : i < slots := by omega
    have cursor : Cursor base 6 s := start
    let data := slotAt memory table
    let acc := scanSlots data bucket kind i
    have body := scan_body cursor regs canonicalSites
      (fun old earlier => nonzero old (Nat.lt_trans (free_index earlier) inside))
      (fun old older => nonzero old (Nat.lt_trans (oldest_index older) inside))
    obtain ⟨mid, bodyReplay, midCursor, midRegs, midStack⟩ := body
    simp only [mem] at bodyReplay midRegs
    obtain ⟨next, advance, nextCursor, nextRegs, nextStack⟩ := advanceRound midCursor midRegs inside canonicalSites
    have nextMem : next.mem = memory := advance.kept.memory.trans (bodyReplay.kept.memory.trans mem)
    have cursorNext : Cursor base (if fuel = 0 then 28 else 6) next := by
      have same : (i + 1 = slots) ↔ fuel = 0 := by omega
      simpa only [nextSite, same] using nextCursor
    rw [← prefix_succ] at nextRegs
    obtain ⟨final, remaining, finalCursor, finalRegs, finalStack⟩ :=
      ih (i + 1) (by omega) cursorNext nextMem nextRegs
    exact ⟨final, (bodyReplay.trans advance).trans remaining, finalCursor, finalRegs,
      finalStack.trans (nextStack.trans midStack)⟩

theorem epilogue {base table bucket kind : Address} {s : Cpu} {acc : Result}
    (start : Cursor base 28 s) (regs : RoundRegs s table bucket kind slots acc)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, FramedReplay base s (endTrace base s.regs.rsp) final ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧
      final.regs.rax = BitVec.ofNat 64 acc.count ∧
      final.regs.rdx = resultAddress table acc.free ∧
      final.regs.rcx = resultAddress table acc.oldest := by
  let m := retire 28 s
  have e28 := site28 s start.live
  have c28 : Cursor base 29 m := start.forward e28 rfl
  have h28 := at_observation start e28.frame rfl
  have r28 : m.regs = _ := e28.registers
  let n := retire 29 m
  have e29 := site29 m c28.live
  have c29 : Cursor base 30 n := c28.forward e29 rfl
  have r29 : n.regs = _ := e29.registers
  have h29 := at_observation c28 e29.frame rfl
  have sameStack : n.regs.rsp = s.regs.rsp := by rw [r29, r28]
  have sameMem := e29.frame.memory.trans e28.frame.memory
  have e30 := return_effect n c29.live (by rwa [sameStack, sameMem])
  have ready : Effect n (retire 30 n) {n.regs with rsp := n.regs.rsp + 8}
      (n.mem.readSize .q n.regs.rsp) := e30
  have h30 := at_observation c29 ready.frame (expected := some (.returnWord n.regs.rsp)) rfl
  have r30 : (retire 30 n).regs = _ := ready.registers
  rw [sameStack] at h30
  refine ⟨_, h28.trans (h29.trans h30), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ready.pc, sameStack, sameMem]
  · simp only [r30, sameStack]
    rfl
  · simpa only [r30, r29, r28] using regs.tally
  · simpa only [r30, r29, r28] using regs.free
  · simpa only [r30, r29, r28] using regs.oldest

end Discv5.Model.NodeCount.X86_64
