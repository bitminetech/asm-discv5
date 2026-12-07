import Proofs.Discv5RequestMessageX86_64Access
import Proofs.Discv5StoreBEX86_64Contract
import Proofs.Discv5StoreBEEthLib

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in read_word_unchanged)
open MsgFinish.X86_64 (child_stack child_memory child_link child_rsp_back)

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

def storeChild (base : Address) (s : Cpu) : Cpu :=
  enterChild s (storeTarget base) (sitePC base 15)

def idBytes (s : Cpu) : List (BitVec 8) := StoreBE.ethlibEncode (requestIdValue s) 8

def storeTrace (s : Cpu) : List StoreBE.X86_64.Observation :=
  StoreBE.X86_64.publicTrace (storeTarget s.rip) (spillAddress s 8) 8 (source s + 1#64)

def adaptStore (e : StoreBE.X86_64.Observation) : Access :=
  ⟨e.fetch, e.width, e.read, e.write.map (fun a => (a, 1))⟩

structure StoreDone (s t : Cpu) : Prop where
  cursor : Cursor s 15 t
  sp : t.regs.rsp = spillAddress s 7
  scratchReg : t.regs.r15 = scratch s
  requestReg : t.regs.rbx = request s
  fromTemp : t.regs.rbp = source s
  contents : t.mem =
    StoreBE.X86_64.writeBytes ((initialized s).writeSize .q (spillAddress s 8) (sitePC s.rip 15))
      (source s + 1#64) (idBytes s)

theorem base_canonical {auth : Authority} {s : Cpu} (entry : Entry auth s) {r : Region}
    (listed : r ∈ code s) (valid : r.Valid) (n : Nat) (inside : n < r.size) :
    canonical (r.base + BitVec.ofNat 64 n) = true :=
  entry.codeCanonical r listed _ (offset_in valid inside)

theorem store_resume_outside {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    ¬(storeCode s).Contains (sitePC s.rip 15) := by
  intro hit
  have region := site_inside entry 15
  have higher : s.rip.toNat ≤ (sitePC s.rip 15).toNat := region.1
  have low := hit.2
  change (sitePC s.rip 15).toNat < (storeTarget s.rip).toNat + 31 at low
  rw [store_nat entry] at low
  have := entry.calleesBelow
  omega

theorem store_entry {auth : Authority} {s u : Cpu} (entry : Entry auth s) (ready : StoreReady s u) :
    StoreBE.X86_64.Entry (storeTarget s.rip) (storeChild s.rip u) := by
  let child := storeChild s.rip u
  have len : child.regs.rdx.toNat = 8 := by
    change u.regs.rdx.toNat = 8
    rw [ready.width]
    rfl
  have ptr : child.regs.rdi = source s + 1#64 := ready.dst
  have sp : child.regs.rsp = spillAddress s 8 := child_stack ready.sp
  have link : child.mem.readSize .q child.regs.rsp = sitePC s.rip 15 := child_link ready.sp
  refine {
    loaded := (child_frame entry ready.cursor.frame ready.sp).outside.store entry
    running := ready.cursor.live
    atEntry := rfl
    length := ?_
    imageFit := store_valid entry
    outputFit := ?_
    stackFit := ?_
    stackAlignment := sp.symm ▸ child_stack_aligned entry
    footprint := ?_
    loopTarget := base_canonical entry (r := storeCode s) (by simp [code]) (store_valid entry) 8
      (show 8 < 31 by decide)
    exitTarget := base_canonical entry (r := storeCode s) (by simp [code]) (store_valid entry) 30
      (show 30 < 31 by decide)
    continuation := link.symm ▸ site_canonical entry 15
    returnOutside := link.symm ▸ store_resume_outside entry }
  · change child.regs.rdx.toNat ≤ 8
    rw [len]
    exact Nat.le_refl _
  · change child.regs.rdi.toNat + child.regs.rdx.toNat ≤ 2^64
    rw [len, ptr, BitVec.toNat_add, source_nat entry]
    have fit := entry.scratchValid
    change (scratch s).toNat + 11016 + 37 < 2^64 at fit
    change ((scratch s).toNat + 11016 + 1) % 2^64 + 8 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change (Region.mk child.regs.rsp 8).Valid
    rw [sp]
    exact child_stack_valid entry
  · change StoreBE.X86_64.Separation (storeTarget s.rip) child.regs.rsp child.regs.rdi child.regs.rdx.toNat
    rw [sp, ptr, len]
    refine ⟨?_, ?_⟩
    · intro i hi j hj eq
      have inCode := offset_in (store_valid entry) (show j < (storeCode s).size from hj)
      exact entry.stableLoans (storeCode s) (by simp [code]) (temporary s) (by simp [writeRegions])
        _ inCode (eq ▸ temp_point entry 1 8 i (by decide) hi)
    · intro i hi j hj eq
      exact entry.temporarySeparate (stack s) (by simp) _
        (slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 8) hj)
        (eq ▸ temp_point entry 1 8 i (by decide) hi)

private theorem store_observe (s : Cpu) (i : Instr)
    (accepted : (StoreBE.X86_64.observe s i).leaf = true) :
    MsgFinish.X86_64.observe s i = adaptStore (StoreBE.X86_64.observe s i) := by
  have leaf : StoreBE.X86_64.instructions.any (fun candidate => decide (i = candidate)) = true := by
    unfold StoreBE.X86_64.observe at accepted
    split at accepted <;> exact accepted
  obtain ⟨checked, known, eq⟩ := List.any_eq_true.mp leaf
  obtain rfl := of_decide_eq_true eq
  simp only [StoreBE.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
  simp [MsgFinish.X86_64.observe, StoreBE.X86_64.observe, adaptStore,
    Ea.addr, Ea.offset, Regs.get]

theorem inline_store {auth : Authority} {s a t : Cpu} {trace : List StoreBE.X86_64.Observation}
    (entry : Entry auth s) (retired : StoreBE.X86_64.Retires (storeTarget s.rip) trace a t)
    (grants : ∀ e ∈ trace, e.leaf = true ∧ ∀ k < e.width,
      (storeCode s).Contains (e.fetch + BitVec.ofNat 64 k))
    (lengths : ∀ e ∈ trace, 0 < e.width) :
    Replay s.rip (continuation s) a (trace.map adaptStore) t := by
  induction retired with
  | stop => exact .done _
  | @next start final opcode events live fetched rest ih =>
    have grant := grants _ List.mem_cons_self
    have pos := lengths _ List.mem_cons_self
    have inside : (storeCode s).Contains start.rip := by
      have here := grant.2 0 pos
      rw [StoreBE.X86_64.observe_fetch, BitVec.add_zero] at here
      exact here
    have tail := ih (fun e seen => grants e (List.mem_cons_of_mem _ seen))
      (fun e seen => lengths e (List.mem_cons_of_mem _ seen))
    have observed : observeAt s.rip start opcode = MsgFinish.X86_64.observe start opcode :=
      if_neg (MsgFinish.X86_64.offset_outside entry.callerCodeValid (store_outside entry inside))
    rw [List.map_cons, ← store_observe start opcode grant.1, ← observed]
    exact .next live (fun eq => entry.returnOutside (storeCode s) (by simp [code]) (eq ▸ inside))
      ((store_fetch entry inside).trans fetched) tail

private theorem kept_ambient {s t : Cpu}
    (kept : StoreBE.X86_64.keptExtras t = StoreBE.X86_64.keptExtras s)
    (old : s.ms = none) (new : t.ms = none) : ambient t = ambient s := by
  cases s
  cases t
  simp_all only [StoreBE.X86_64.keptExtras, Prod.mk.injEq, ambient]

theorem call_store {auth : Authority} {s u : Cpu} (callee : CheckedStore)
    (entry : Entry auth s) (ready : StoreReady s u) :
    ∃ t, Replay s.rip (continuation s) u (callEvent s 14 :: (storeTrace s).map adaptStore) t ∧
      StoreDone s t ∧ TraceGranted auth s (callEvent s 14 :: (storeTrace s).map adaptStore) := by
  let child := storeChild s.rip u
  have accepted := store_entry entry ready
  have size : child.regs.rdx.toNat = 8 := by
    change u.regs.rdx.toNat = 8
    rw [ready.width]
    rfl
  have childPtr : child.regs.rdi = source s + 1#64 := ready.dst
  have childSP : child.regs.rsp = spillAddress s 8 := child_stack ready.sp
  have childLink : child.mem.readSize .q child.regs.rsp = sitePC s.rip 15 := child_link ready.sp
  have value : child.regs.rsi = requestIdValue s := ready.data
  have facts := StoreBE.X86_64.fetchedCall_effect accepted.loaded accepted.running accepted.atEntry
    accepted.length accepted.loopTarget accepted.exitTarget accepted.continuation accepted.footprint
  dsimp only at facts
  generalize StoreBE.X86_64.executeCall child = t at facts
  obtain ⟨native, _, _, ret, live, _, _, memory, _⟩ := facts
  rw [size, childPtr, childSP] at native
  have full : StoreBE.X86_64.Call (storeTarget s.rip) child t (storeTrace s) := by
    refine ⟨native, ret, ?_⟩
    intro ev selected equality
    obtain ⟨off, positive, fit, pc⟩ := StoreBE.X86_64.trace_fetches selected
    have high : off < 31 := by omega
    apply store_resume_outside entry
    rw [← childLink, ← equality, pc]
    exact offset_in (store_valid entry) (show off < (storeCode s).size from high)
  have granted := (callee.memorySafety _ child t _ accepted full).1
  have abi := callee.abi _ child t _ accepted full
  have traceReads := (callee.memorySafety _ child t _ accepted full).2.1
  have allowed : TraceGranted auth s (callEvent s 14 :: (storeTrace s).map adaptStore) := by
    apply grants_cons (grant_call entry 14 rfl)
    intro e selected
    obtain ⟨ev, found, rfl⟩ := List.mem_map.mp selected
    obtain ⟨_, positive, _, _⟩ := StoreBE.X86_64.trace_fetches found
    refine ⟨positive, ?_, ?_, ?_⟩
    · intro k hk
      have within := (granted ev found).2 k hk
      exact ⟨⟨storeCode s, by simp [code], within⟩, entry.codeExecutable (storeCode s) (by simp [code]) _ within⟩
    · intro addr n read k hk
      have directly : ev.read = some (addr, n) := read
      have row : (addr, n) ∈ (storeTrace s).filterMap StoreBE.X86_64.Observation.read :=
        List.mem_filterMap.mpr ⟨ev, found, directly⟩
      rw [traceReads] at row
      have pair : (addr, n) = (child.regs.rsp, 8) := List.mem_singleton.mp row
      injection pair with base width
      subst n
      have inside : (stack s).Contains (addr + BitVec.ofNat 64 k) := by
        rw [base, childSP]
        exact slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 8) hk
      exact ⟨.inr (.inl inside), entry.stackReadable _ (.inl inside)⟩
    · intro addr n write k hk
      cases checkedWrite : ev.write with
      | none => simp [adaptStore, checkedWrite] at write
      | some ptr =>
        have pair : (ptr, 1) = (addr, n) :=
          Option.some.inj (by simpa only [adaptStore, checkedWrite, Option.map_some] using write)
        injection pair with base width
        subst addr
        subst n
        have zero : k = 0 := by omega
        subst k
        simp only [BitVec.add_zero]
        have seen : ptr ∈ (StoreBE.X86_64.publicTrace (storeTarget s.rip) (spillAddress s 8) 8
          (source s + 1#64)).filterMap StoreBE.X86_64.Observation.write :=
          List.mem_filterMap.mpr ⟨ev, found, checkedWrite⟩
        rw [StoreBE.X86_64.trace_writes] at seen
        obtain ⟨idx, listed, rfl⟩ := List.mem_map.mp seen
        have inside := temp_point entry 1 8 idx (by decide) (List.mem_range.mp listed)
        exact ⟨⟨temporary s, by simp [writeRegions], inside⟩, entry.writable (temporary s) (by simp [writeRegions]) _ inside⟩
  have first := direct_call (j := 15) entry ready.cursor ready.sp (storeTarget s.rip) (-10273#64)
    rfl (store_call_target s.rip) (site_add _ 14 15 5#64 rfl)
    (by simpa only [BitVec.add_zero] using base_canonical entry (r := storeCode s) (by simp [code]) (store_valid entry) 0 (show 0 < 31 by decide))
  have rest := inline_store entry native granted (fun ev hit => by
    obtain ⟨_, positive, _, _⟩ := StoreBE.X86_64.trace_fetches hit
    exact positive)
  have baseFrame := child_frame (target := storeTarget s.rip) (resume := sitePC s.rip 15) entry ready.cursor.frame ready.sp
  have finalFrame : StackFrame s t.mem := by
    have untouched (p : Address) (out : ¬(temporary s).Contains p) : t.mem.read p = child.mem.read p := by
      apply (callee.memorySafety _ child t _ accepted full).2.2.2
      have eq : StoreBE.X86_64.output child = ⟨source s + 1#64, 8⟩ := by
        unfold StoreBE.X86_64.output
        rw [size, childPtr]
      rw [eq]
      intro hit
      refine out ⟨?_, ?_⟩
      · have lower : (source s).toNat + 1 = (source s + 1#64).toNat := by
          rw [BitVec.toNat_add, source_nat entry]
          have fit := entry.scratchValid
          change (scratch s).toNat + 11016 + 37 < 2^64 at fit
          change (scratch s).toNat + 11016 + 1 = ((scratch s).toNat + 11016 + 1) % 2^64
          exact (Nat.mod_eq_of_lt (by omega)).symm
        have start : (source s + 1#64).toNat ≤ p.toNat := hit.1
        change (source s).toNat ≤ p.toNat
        omega
      · have upper : p.toNat < (source s + 1#64).toNat + 8 := hit.2
        have fit := entry.scratchValid
        change (scratch s).toNat + 11016 + 37 < 2^64 at fit
        rw [BitVec.toNat_add, source_nat entry] at upper
        change p.toNat < ((scratch s).toNat + 11016 + 1) % 2^64 + 8 at upper
        rw [Nat.mod_eq_of_lt (by omega)] at upper
        change p.toNat < (source s).toNat + 37
        rw [source_nat entry]
        omega
    refine ⟨fun p outside => (untouched p (fun inTemp => outside ⟨temporary s, by simp [writeRegions], inTemp⟩)).trans
      (baseFrame.outside p outside), ?_⟩
    intro i hi
    rw [← baseFrame.saved i hi]
    apply read_word_unchanged
    intro j hj
    apply untouched
    exact entry.temporarySeparate (stack s) (by simp) _ (slot_inside entry (by omega) (by omega) hj)
  have env : ambient t = ambient child := kept_ambient abi.2.1 accepted.running live
  have fromTemp : t.regs.rbp = u.regs.rbp := by
    have eq := congrArg Regs.rbp abi.1
    exact eq
  have requestReg : t.regs.rbx = u.regs.rbx := by
    have eq := congrArg Regs.rbx abi.1
    exact eq
  have scratchReg : t.regs.r15 = u.regs.r15 := by
    have eq := congrArg Regs.r15 abi.1
    exact eq
  refine ⟨t, first.append rest, ⟨⟨ret.trans childLink, live, finalFrame, env.trans ready.cursor.stable⟩, ?_,
    scratchReg.trans ready.scratchReg, requestReg.trans ready.requestReg, fromTemp.trans ready.fromTemp, ?_⟩, allowed⟩
  · rw [abi.2.2.1, childSP, child_rsp_back]
  · have inputMemory : child.mem = u.mem.writeSize .q (spillAddress s 8) (sitePC s.rip 15) :=
      child_memory ready.sp
    rw [memory, size, childPtr, value, ← StoreBE.ethlibEncode_eq_encode, inputMemory, ready.memory]
    rfl

end Discv5.RequestMessage.X86_64
