import Proofs.Discv5EntrySetRISCV64ShiftGranted
import Proofs.Discv5EntrySetRISCV64InvokePublic

namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.CandidateFind.RISCV64 (lowProduct)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem plain_shift_event (s t : Machine) (base : Address) (i : SiteIndex)
    (member : i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58) :
    observation s base i = observation t base i := by
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def shiftRoundTrace (initial : Machine) (base : Address) (j : Nat) : List Access :=
  [observation initial base 48,observation initial base 49,observation initial base 50,
   observation initial base 51,observation initial base 52,observation initial base 53,
   observation initial base 54,observation initial base 55] ++
  (Discv5.Copy.RISCV64.publicTrace (copyPC base) 96 (slotAddress initial j) (slotAddress initial (j-1))).map copyAccess ++
  [observation initial base 56,observation initial base 57]

private theorem scale_product (i : Nat) (bound : i < 16) :
    mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 i) 96#64 lowProduct.result_part =
      BitVec.ofNat 64 (i * 96) := by
  have finite : ∀ j : Fin 16,
      mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 j.val)
        96#64 lowProduct.result_part = BitVec.ofNat 64 (j.val * 96) := by decide +kernel
  exact finite ⟨i, bound⟩

private theorem dec_index {j : Nat} (positive : 0 < j) :
    BitVec.ofNat 64 j + (-1#12).signExtend 64 = BitVec.ofNat 64 (j - 1) := by
  have step : BitVec.ofNat 64 j = BitVec.ofNat 64 (j - 1) + 1#64 := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel positive]
  rw [step, BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem previous_slot (s : Machine) {j : Nat} (positive : 0 < j) :
    slotAddress s j + (-96#12).signExtend 64 = slotAddress s (j - 1) := by
  have num : 96 * j = 96 * (j - 1) + 96 := by omega
  simp only [slotAddress,tableAddress,entriesOffset,slotSize]
  rw [num, BitVec.ofNat_add]
  simp only [BitVec.add_assoc]
  have cancel : (96#64) + (-96#12).signExtend 64 = 0 := by decide
  rw [cancel]
  simp

theorem shift_step_public {p : Placement} {initial s : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (start : ShiftRegisters p initial base i j s) (more : i < j) (fit : j < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ ShiftRegisters p initial base i (j-1) t ∧
      (∀ k < 96, (view p t).byteAt (slotAddress initial j + BitVec.ofNat 64 k) =
        (view p s).byteAt (slotAddress initial (j-1) + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(slotRegion initial j).Contains a → (Readable initial a ∨ Writable initial a) →
        t.mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]?) ∧ trace.length = 684 ∧ trace = shiftRoundTrace initial base j := by
  let index := BitVec.ofNat 64 i
  let current := BitVec.ofNat 64 j
  have previousFit : j - 1 < 16 := by omega
  have branchTest : (if false then decide (index.toNat < current.toNat)
      else decide (current.toNat ≤ index.toNat)) = false := by
    change decide ((BitVec.ofNat 64 j).toNat ≤ (BitVec.ofNat 64 i).toNat) = false
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact decide_eq_false (Nat.not_le_of_lt more)
  obtain ⟨a, ca⟩ := start.cursor.orderAt (j := (49 : SiteIndex)) entry .x22 .x24 index current false false 34
    (by simpa [prepared,Gpr.read,read_put_other] using start.index)
    (by simpa [prepared,Gpr.read,read_put_other] using start.current) rfl branchTest rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (50 : SiteIndex)) entry .x5 .zero 0 96 rfl rfl rfl
  obtain ⟨c, cc⟩ := cb.multiplyAt (j := (51 : SiteIndex)) entry .x5 .x24 .x5 current 96
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,jumpTo,read_put_other] using start.current)
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put]) rfl rfl
  obtain ⟨d, cd⟩ := cc.addAt (j := (52 : SiteIndex)) entry .x10 .x9 (stateAddress initial) 504
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,jumpTo,read_put_other] using start.state) rfl rfl
  obtain ⟨e, ce⟩ := cd.sumAt (j := (53 : SiteIndex)) entry .x10 .x10 .x5
    (stateAddress initial + 504#64) (BitVec.ofNat 64 (j*96))
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put])
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put,current,scale_product j fit]) rfl rfl
  obtain ⟨f, cf⟩ := ce.addAt (j := (54 : SiteIndex)) entry .x11 .x10 (slotAddress initial j) (-96)
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put,slotAddress,tableAddress,entriesOffset,slotSize,Nat.mul_comm]) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (55 : SiteIndex)) entry .x12 .zero 0 96 rfl rfl rfl
  let t49 := jumpTo s (sitePC base 49)
  let t50 := writeAdvance base 49 t49 .x5 (0 + (96#12).signExtend 64) (sitePC base 50)
  let t51 := writeAdvance base 50 t50 .x5
    (mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 current 96#64 lowProduct.result_part) (sitePC base 51)
  let t52 := writeAdvance base 51 t51 .x10 (stateAddress initial + (504#12).signExtend 64) (sitePC base 52)
  let t53 := writeAdvance base 52 t52 .x10 (stateAddress initial + 504#64 + BitVec.ofNat 64 (j*96)) (sitePC base 53)
  let t54 := writeAdvance base 53 t53 .x11 (slotAddress initial j + (-96#12).signExtend 64) (sitePC base 54)
  let t55 := writeAdvance base 54 t54 .x12 (0 + (96#12).signExtend 64) (sitePC base 55)
  have gotDst : t55.regs.get? .x10 = some (slotAddress initial j) := by
    simp [t55,t54,t53,prepared,Gpr.write,writeAdvance,read_put_other,read_put,
      slotAddress,tableAddress,entriesOffset,slotSize,Nat.mul_comm]
  have gotSrc : t55.regs.get? .x11 = some (slotAddress initial (j-1)) := by
    rw [← previous_slot initial (by omega : 0 < j)]
    simp [t55,t54,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  have gotLen : t55.regs.get? .x12 = some (BitVec.ofNat 64 96) := by
    simp [t55,prepared,Gpr.write,writeAdvance,read_put_other,read_put]
  obtain ⟨callTrace,u,call,after,copied,callLength,callShape⟩ := cg.invokeCopy_public (j := (56 : SiteIndex)) entry checked
    (by simp [callOffsets] : 158 ∈ callOffsets) rfl (-4622) rfl rfl rfl rfl
    gotDst gotSrc gotLen (by decide) (slot_valid entry previousFit) (slot_valid entry fit)
    (slots_disjoint entry previousFit fit (by omega))
    (fun _ own => slot_readable entry previousFit own) (fun _ own => slot_writable entry fit own)
  have cur : u.regs.get? .x24 = some current := by
    rw [copied.registers .x24 rfl]
    simpa [enterCopy,t55,t54,t53,t52,t51,t50,t49,prepared,Gpr.write,writeAdvance,jumpTo,read_put_other] using start.current
  obtain ⟨h,ch⟩ := after.addAt (j := (57 : SiteIndex)) entry .x24 .x24 current (-1)
    (by simpa [prepared,Gpr.read,read_put_other] using cur) rfl rfl
  obtain ⟨back,out⟩ := ch.jumpAt (j := (48 : SiteIndex)) entry (-32) rfl rfl
  have readBack (r : Register) (stays : Discv5.Copy.RISCV64.WritableRegister r = false)
      (pc : r ≠ .PC) (next : r ≠ .nextPC) (x24 : r ≠ .x24) :
      (jumpTo (writeAdvance base 56 u .x24 (current + (-1#12).signExtend 64) (sitePC base 57))
        (sitePC base 48)).regs.get? r = (enterCopy base 158 t55).regs.get? r := by
    simpa [jumpTo,writeAdvance,prepared,Gpr.write,read_put_other,pc,next,x24] using copied.registers r stays
  have prefixRun := (((((a.append b).append c).append d).append e).append f).append g
  refine ⟨_,_,((prefixRun.append call).append h).append back,⟨out,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact (copied.keepSpills entry (fun a own => slot_in_table entry fit a own) (start.spills.same rfl)).same rfl
  all_goals try simp [enterCopy,t55,t54,t53,t52,t51,t50,t49,prepared,Gpr.write,writeAdvance,jumpTo,read_put_other,
    copied.registers .x9 rfl,copied.registers .x18 rfl,copied.registers .x19 rfl,copied.registers .x20 rfl,
    copied.registers .x21 rfl,copied.registers .x22 rfl,copied.registers .x23 rfl,
    start.state,start.key,start.keySize,start.value,start.valueSize,start.index,start.count]
  · simpa [jumpTo,writeAdvance,prepared,Gpr.write,read_put_other,read_put,dec_index (by omega : 0 < j)]
      using congrArg some (dec_index (j := j) (by omega))
  · intro k bound
    simpa [view,enterCopy,t55,t54,t53,t52,t51,t50,t49,prepared,Gpr.write,writeAdvance,jumpTo] using copied.writes k bound
  · intro addr away readable
    simpa [enterCopy,t55,t54,t53,t52,t51,t50,t49,prepared,Gpr.write,writeAdvance,jumpTo,slotRegion] using copied.outside addr away readable
  · simp [prefixRun,List.length_append,callLength]

  · simp only [shiftRoundTrace,callShape,List.append_assoc,List.singleton_append]
    congr 1 <;> first
      | exact plain_shift_event _ _ base 48 (by decide)
      | exact plain_shift_event _ _ base 49 (by decide)
      | exact plain_shift_event _ _ base 50 (by decide)
      | exact plain_shift_event _ _ base 51 (by decide)
      | exact plain_shift_event _ _ base 52 (by decide)
      | exact plain_shift_event _ _ base 53 (by decide)
      | exact plain_shift_event _ _ base 54 (by decide)
      | exact plain_shift_event _ _ base 55 (by decide)
      | exact plain_shift_event _ _ base 56 (by decide)
      | exact plain_shift_event _ _ base 57 (by decide)


def shiftLoopTrace (s : Machine) (base : Address) : Nat → Nat → List Access
  | _, 0 => [observation s base 48]
  | j, fuel + 1 => shiftRoundTrace s base j ++ shiftLoopTrace s base (j-1) fuel

private theorem shift_end_public {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ShiftRegisters p s base i i t) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftEnd p s base i u ∧ Shifted p s t u i i ∧ trace.length = 1 ∧ trace = [observation s base 48] := by
  let index := BitVec.ofNat 64 i
  have test : (if false then decide (index.toNat < index.toNat) else decide (index.toNat ≤ index.toNat)) = true := by simp
  obtain ⟨run,cursor⟩ := start.cursor.orderAt (j := (58 : SiteIndex)) entry .x22 .x24 index index false true 34
    (by simpa [prepared,Gpr.read,read_put_other] using start.index)
    (by simpa [prepared,Gpr.read,read_put_other] using start.current) rfl test rfl
  refine ⟨_,_,run,⟨cursor,start.spills.same rfl,?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl,?_⟩
  all_goals try simp [jumpTo,read_put_other,start.state,start.key,start.keySize,start.value,start.valueSize,start.index,start.count]
  · constructor
    · intro k fit j fj
      rw [if_neg (by omega)]
      rfl
    · intros
      rfl
  · exact plain_shift_event _ _ base 48 (by decide)

theorem shift_loop_public {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (start : ShiftRegisters p s base i j t) (within : i ≤ j) (fit : j < 16) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftEnd p s base i u ∧ Shifted p s t u i j ∧
      trace.length = 684 * (j - i) + 1 ∧ trace = shiftLoopTrace s base j (j - i) := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    by_cases done : j = i
    · subst j
      simpa using shift_end_public entry start
    obtain ⟨headTrace,u,head,again,write,frame,headLength,headShape⟩ := shift_step_public entry checked start (by omega) fit
    obtain ⟨tailTrace,v,tail,terminal,shifted,tailLength,tailShape⟩ := ih (j-1) (by omega) again (by omega) (by omega)
    refine ⟨_,v,head.append tail,terminal,⟨?_,?_⟩,?_,?_⟩
    · intro k fits byte byteFit
      rw [shifted.slots k fits byte byteFit]
      by_cases top : j = k
      · subst k
        rw [if_neg (by omega : ¬(i < j ∧ j ≤ j-1)), if_pos ⟨by omega, Nat.le_refl _⟩]
        exact write byte byteFit
      · have sameIndex : (if i < k ∧ k ≤ j-1 then k-1 else k) =
            (if i < k ∧ k ≤ j then k-1 else k) := by
          by_cases index : i < k ∧ k ≤ j
          · rw [if_pos index, if_pos ⟨index.1, by omega⟩]
          · rw [if_neg index, if_neg (by omega)]
        rw [sameIndex]
        let source := if i < k ∧ k ≤ j then k - 1 else k
        have valid : source < 16 := by dsimp [source]; split <;> omega
        have distinct : j ≠ source := by dsimp [source]; split <;> omega
        apply shiftedByte_mem
        have inside : (slotRegion s source).Contains (slotAddress s source + BitVec.ofNat 64 byte) :=
          offset_in_region (slot_valid entry valid) byteFit
        exact frame _ (fun hit => slots_disjoint entry fit valid distinct _ hit inside)
          (.inl (slot_readable entry valid inside))
    · intro a outside readable
      exact (shifted.outside a (fun k left right => outside k left (by omega)) readable).trans
        (frame a (outside j (by omega) (by omega)) readable)
    · simp only [List.length_append,headLength,tailLength]
      omega
    · rw [headShape,tailShape]
      have step : j - i = (j - 1 - i) + 1 := by omega
      rw [step]
      rfl




theorem shift_round_trace_public {p q : Placement} {s t : Machine} {base : Address} {j : Nat}
    (pub : SamePublic p q s t) : shiftRoundTrace s base j = shiftRoundTrace t base j := by
  have slotSame (k : Nat) : slotAddress s k = slotAddress t k := by
    simp [slotAddress,tableAddress,pub.state]
  unfold shiftRoundTrace
  rw [slotSame j,slotSame (j-1)]
  repeat first
    | rw [plain_shift_event s t base 48 (by decide)]
    | rw [plain_shift_event s t base 49 (by decide)]
    | rw [plain_shift_event s t base 50 (by decide)]
    | rw [plain_shift_event s t base 51 (by decide)]
    | rw [plain_shift_event s t base 52 (by decide)]
    | rw [plain_shift_event s t base 53 (by decide)]
    | rw [plain_shift_event s t base 54 (by decide)]
    | rw [plain_shift_event s t base 55 (by decide)]
    | rw [plain_shift_event s t base 56 (by decide)]
    | rw [plain_shift_event s t base 57 (by decide)]

theorem shift_loop_trace_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) (j fuel : Nat) : shiftLoopTrace s base j fuel = shiftLoopTrace t base j fuel := by
  induction fuel generalizing j with
  | zero => simp [shiftLoopTrace,plain_shift_event s t base 48 (by decide)]
  | succ fuel ih => simp only [shiftLoopTrace,shift_round_trace_public pub,ih]


theorem plain_route_event (s t : Machine) (base : Address) (i : SiteIndex)
    (member : i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 58) :
    observation s base i = observation t base i := by
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def spaceDecisionTrace (s : Machine) (base : Address) (last : Prop) [Decidable last] : List Access :=
  if last then [observation s base 42,observation s base 43,observation s base 44]
  else [observation s base 45,observation s base 46]

theorem space_decision_public {p : Placement} {initial s : Machine} {base : Address} {index : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base index false s)
    (space : count p initial < capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧
      Cursor p initial base (if index = count p initial then 58 else 47) t ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r) ∧
      t.mem = (spillMemory p initial 13).mem ∧ trace = spaceDecisionTrace initial base (index = count p initial) := by
  let n := mappedBytes (view p initial) (countAddress initial) 8
  have nNat : n.toNat < 16 := by simpa [n,count,capacity] using space
  by_cases last : index = count p initial
  · have c : Cursor p initial base 42 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (43 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = false := by simp [show ¬16 ≤ n.toNat by omega]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (44 : SiteIndex)) entry .x23 .x17 n 16 false false 104
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    obtain ⟨d,cd⟩ := cb.jumpAt (j := (58 : SiteIndex)) entry 44 rfl rfl
    refine ⟨_,_,(a.append b).append d,by simpa [last] using cd,?_,?_,?_⟩
    · intro r pc next temp
      simp [jumpTo,prepared,writeAdvance,Gpr.write,read_put_other,pc,next,temp]
    · exact exit.memory
    · simp only [spaceDecisionTrace,if_pos last,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
      congr 1 <;> first
        | exact plain_route_event _ _ base 42 (by decide)
        | exact plain_route_event _ _ base 43 (by decide)
        | exact plain_route_event _ _ base 44 (by decide)
  · have c : Cursor p initial base 45 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (46 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = false := by simp [show ¬16 ≤ n.toNat by omega]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (47 : SiteIndex)) entry .x23 .x17 n 16 false false 96
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    refine ⟨_,_,a.append b,by simpa [last] using cb,?_,?_,?_⟩
    · intro r pc next temp
      simp [jumpTo,prepared,writeAdvance,Gpr.write,read_put_other,pc,next,temp]
    · exact exit.memory
    · simp only [spaceDecisionTrace,if_neg last,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
      congr 1 <;> first
        | exact plain_route_event _ _ base 45 (by decide)
        | exact plain_route_event _ _ base 46 (by decide)


/-- Start the native shift loop after the non-full, non-append decision. -/
theorem shift_from_exit_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i false s) (space : count p initial < capacity)
    (inside : i < count p initial) :
    ∃ trace u, Replay base (link initial) s trace u ∧ ShiftEnd p initial base i u ∧
      Shifted p initial s u i (count p initial) ∧ trace = (spaceDecisionTrace initial base False ++ [observation initial base 47]) ++ shiftLoopTrace initial base (count p initial) (count p initial - i) := by
  obtain ⟨decision,t,route,cursor,keeps,memory,routeShape⟩ := space_decision_public entry exit space
  have different : i ≠ count p initial := by omega
  have at47 : Cursor p initial base 47 t := by simpa [different] using cursor
  have countReg : t.regs.get? .x23 = some (BitVec.ofNat 64 (count p initial)) := by
    rw [keeps .x23 (by decide) (by decide) (by decide),exit.length]
    simp [count,BitVec.ofNat_toNat]
  obtain ⟨move,at48⟩ := at47.moveAt (j := (48 : SiteIndex)) entry .x24 .x23
    (BitVec.ofNat 64 (count p initial))
    (by simpa [prepared,Gpr.read,read_put_other] using countReg) rfl rfl
  have spills : SpillIntact p initial t := by
    intro a _
    rw [memory]
  have head : ShiftRegisters p initial base i (count p initial)
      (writeAdvance base 47 t .x24 (BitVec.ofNat 64 (count p initial)) (sitePC base 48)) := by
    refine ⟨at48,spills.same rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put,
      keeps,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,exit.index,exit.length]
  obtain ⟨loop,u,path,done,shifted,length,loopShape⟩ := shift_loop_public entry checked head (by omega) (by simpa [capacity] using space)
  refine ⟨_,u,(route.append move).append path,done,⟨?_,?_⟩,?_⟩
  · intro k fit byte byteFit
    rw [shifted.slots k fit byte byteFit]
    apply shiftedByte_mem
    change t.mem[_]? = s.mem[_]?
    rw [memory,exit.memory]
  · intro a away readable
    exact (shifted.outside a away readable).trans (by change t.mem[_]? = s.mem[_]?; rw [memory,exit.memory])

  · rw [routeShape,loopShape]
    simp only [different,spaceDecisionTrace,if_neg]
    congr 1

theorem append_from_exit_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base i false s)
    (space : count p initial < capacity) (last : i = count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ ShiftEnd p initial base i t ∧ t.mem = s.mem ∧ trace = spaceDecisionTrace initial base True := by
  obtain ⟨trace,t,run,cursor,keeps,memory,shape⟩ := space_decision_public entry exit space
  have at58 : Cursor p initial base 58 t := by simpa [last] using cursor
  have intact : SpillIntact p initial t := by intro a _; rw [memory]
  refine ⟨trace,t,run,⟨at58,intact,?_,?_,?_,?_,?_,?_,?_⟩,memory.trans exit.memory.symm,by simpa [last] using shape⟩
  all_goals simp [keeps,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,exit.index,exit.length]




def countCommitTrace (s : Machine) (base : Address) : List Access :=
  [observation s base 58,
   ⟨sitePC base 59, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 59) (siteAt 59).encoding,
    none, some (countAddress s, 8)⟩]

theorem commit_count_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : ShiftEnd p initial base i s) :
    let current := mappedBytes (view p initial) (countAddress initial) 8
    let next := current + (1#12).signExtend 64
    let incremented := writeAdvance base 58 s .x23 next (sitePC base 59)
    let result := put (Discv5.Bucket.RISCV64.patchWord (prepared base 59 incremented)
      (p.physical (countAddress initial)) next) .PC (sitePC base 60)
    ∃ trace, Replay base (link initial) s trace result ∧ Cursor p initial base 60 result ∧ trace.length = 2 ∧ trace = countCommitTrace initial base := by
  let current := mappedBytes (view p initial) (countAddress initial) 8
  let next := current + (1#12).signExtend 64
  obtain ⟨a,ca⟩ := start.cursor.addAt (j := (59 : SiteIndex)) entry .x23 .x23 current 1
    (by simpa [prepared,Gpr.read,read_put_other,current] using start.count) rfl rfl
  have owned (k : Nat) (fit : k < 8) : Writable initial (stateAddress initial + (496#12).signExtend 64 + BitVec.ofNat 64 k) := by
    refine ⟨table initial,by simp [writeRegions],?_⟩
    simpa [countAddress,countOffset] using count_inside entry k fit
  have aligned : (stateAddress initial + (496#12).signExtend 64).toNat % 8 = 0 := by
    simpa [countAddress,countOffset] using count_aligned entry
  obtain ⟨b,cb⟩ := ca.storeAt (j := (60 : SiteIndex)) entry .x23 .x9 (stateAddress initial) next 496
    (by simpa [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other] using start.state)
    (by simp [prepared,Gpr.read,Gpr.write,writeAdvance,read_put_other,read_put,next]) owned aligned rfl rfl
  let incremented := writeAdvance base 58 s .x23 next (sitePC base 59)
  refine ⟨[observation s base 58,observation incremented base 59],?_,?_,rfl,?_⟩
  · simpa [incremented,current,next,countAddress,countOffset] using a.append b
  · simpa [incremented,current,next,countAddress,countOffset] using cb

  · have storeEq : observation incremented base 59 =
        ⟨sitePC base 59, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 59) (siteAt 59).encoding,
          none, some (countAddress initial, 8)⟩ := by
      change Access.mk _ _ none (some (((incremented.regs.get? .x9).getD 0) + (496#12).signExtend 64, 8)) = _
      simp [incremented,writeAdvance,prepared,Gpr.write,read_put_other,start.state,countAddress,countOffset]
    simp [countCommitTrace,storeEq,plain_route_event s initial base 58 (by decide)]

theorem count_ready_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : ShiftEnd p initial base i s) :
    ∃ trace t, Replay base (link initial) s trace t ∧ UpdateRegisters p initial base i t ∧
      t.mem = (Discv5.Bucket.RISCV64.patchWord s (p.physical (countAddress initial))
        (mappedBytes (view p initial) (countAddress initial) 8 + 1#64)).mem ∧ trace.length = 2 ∧ trace = countCommitTrace initial base := by
  let next := mappedBytes (view p initial) (countAddress initial) 8 + (1#12).signExtend 64
  let incremented := writeAdvance base 58 s .x23 next (sitePC base 59)
  let result := put (Discv5.Bucket.RISCV64.patchWord (prepared base 59 incremented)
    (p.physical (countAddress initial)) next) .PC (sitePC base 60)
  obtain ⟨trace,run,cursor,length,shape⟩ := commit_count_public entry start
  have intact : SpillIntact p initial (prepared base 59 incremented) := start.spills.same rfl
  have saved : SpillIntact p initial result := (intact.patchCount entry next).same rfl
  refine ⟨trace,result,run,⟨cursor,saved,?_,?_,?_,?_,?_,?_⟩,rfl,length,shape⟩
  all_goals simp [result,incremented,next,Discv5.Bucket.RISCV64.word_regs,writeAdvance,prepared,Gpr.write,read_put_other,
    start.state,start.key,start.keySize,start.value,start.valueSize,start.index]



def reserveTrace (s : Machine) (base : Address) (i n : Nat) (same : Bool) : List Access :=
  if same then [] else
    (if i = n then spaceDecisionTrace s base True
     else (spaceDecisionTrace s base False ++ [observation s base 47]) ++ shiftLoopTrace s base n (n - i)) ++ countCommitTrace s base

theorem reserve_public {p : Placement} {initial s : Machine} {base : Address} {i : Nat} {same : Bool}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i same s) (within : i ≤ count p initial)
    (space : same = false → count p initial < capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ UpdateRegisters p initial base i t ∧
      trace = reserveTrace initial base i (count p initial) same := by
  cases same with
  | true =>
    exact ⟨[],s,.done s,replacement_ready exit,by rfl⟩
  | false =>
    have available := space rfl
    by_cases last : i = count p initial
    · obtain ⟨a,u,run,ready,_,shape⟩ := append_from_exit_public entry exit available last
      obtain ⟨b,t,advance,update,_,_,tail⟩ := count_ready_public entry ready
      exact ⟨_,t,run.append advance,update,by simp [reserveTrace,last,shape,tail]⟩
    · obtain ⟨a,u,run,ready,_,shape⟩ := shift_from_exit_public entry checked exit available (by omega)
      obtain ⟨b,t,advance,update,_,_,tail⟩ := count_ready_public entry ready
      exact ⟨_,t,run.append advance,update,by simp [reserveTrace,last,shape,tail]⟩

theorem reserve_trace_public {p q : Placement} {s t : Machine} {base : Address} {i n : Nat} {same : Bool}
    (pub : SamePublic p q s t) : reserveTrace s base i n same = reserveTrace t base i n same := by
  have countAddressSame : countAddress s = countAddress t := by simp [countAddress,pub.state]
  unfold reserveTrace
  cases same <;> simp only [Bool.false_eq_true,if_false,if_true]
  split <;> simp only [spaceDecisionTrace,if_true,if_false,countCommitTrace,countAddressSame]
  all_goals try rw [shift_loop_trace_public pub]
  all_goals repeat first
    | rw [plain_route_event s t base 42 (by decide)]
    | rw [plain_route_event s t base 43 (by decide)]
    | rw [plain_route_event s t base 44 (by decide)]
    | rw [plain_route_event s t base 45 (by decide)]
    | rw [plain_route_event s t base 46 (by decide)]
    | rw [plain_route_event s t base 47 (by decide)]
    | rw [plain_route_event s t base 58 (by decide)]

end Discv5.EntrySet.RISCV64
