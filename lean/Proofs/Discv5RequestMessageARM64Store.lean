import Proofs.Discv5RequestMessageARM64Access
import Proofs.Discv5StoreBEARM64Replay
import Proofs.Discv5MsgFinishARM64Calls
import Proofs.Discv5StoreBEEthLib

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.Bucket.ARM64 (offset_in)

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

def storeChild (base : Address) (s : State) : State := enter s (sitePC base 17) (storeTarget base)

theorem store_branch {s t : State} (entry : Entry s) (ready : StoreReady s t) :
    Replay s.pc (returnPC s) t [plain s.pc 16] (storeChild s.pc t) :=
  direct_call entry ready.cursor (-10576#64) (storeTarget s.pc) rfl rfl (store_call_target s.pc)

theorem temporary_point {s : State} (entry : Entry s) (off width ix : Nat)
    (fit : off + width ≤ 37) (within : ix < width) :
    (temporary s).Contains (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 ix) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (temporary_valid entry) (by change off + ix < 37; omega)

theorem store_input {s t : State} (entry : Entry s) (ready : StoreReady s t) :
    StoreBE.ARM64.Entry (storeTarget s.pc) (storeChild s.pc t) := by
  let child := storeChild s.pc t
  have output : StoreBE.ARM64.output child = ⟨source s + 1#64, 8⟩ := by
    change Region.mk (t.readReg64 .x0) (t.readReg64 .x2).toNat = _
    rw [ready.dst, ready.size]
    rfl
  have sp : child.sp = (stack s).base := ready.cursor.sp
  have lr : child.readReg64 .lr = sitePC s.pc 17 := rfl
  have geometry := entry.scratchValid
  change (scratch s).toNat + 11016 + 37 < 2^64 at geometry
  have nat : (source s + 1#64).toNat = (scratch s).toNat + 11017 := by
    rw [BitVec.toNat_add, source_nat entry]
    change ((scratch s).toNat + 11016 + 1) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  refine {
    loaded := store_live entry ready.cursor.mem
    running := ready.cursor.live
    atEntry := rfl
    length := by rw [output]; exact (by decide : 8 ≤ 8)
    imageFit := store_code_valid entry
    outputFit := ?_
    writable := ?_
    stackAligned := sp.symm ▸ stack_aligned entry
    linkAligned := by rw [lr, site_nat entry]; have := (entry.callerImage 0).1; simp [sitePC] at this; omega
    linkExecutable := (ready.cursor.mem.execute _ _).trans (caller_exec entry 17)
    returnOutside := ?_ }
  · rw [output]
    change (source s + 1#64).toNat + 8 ≤ 2^64
    rw [nat]
    omega
  · change StoreBE.ARM64.OutputGrant (storeTarget s.pc) (StoreBE.ARM64.output child).base child.mem
      (StoreBE.ARM64.output child).size
    rw [output]
    intro i hi
    change i < 8 at hi
    have write := temp_grant entry ready.cursor.mem (1 + i) 1 (by omega)
    have inside := temporary_point entry 1 8 i (by decide) hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at write
    refine ⟨write, fun j hj eq => ?_⟩
    have text := offset_in (store_code_valid entry) (show j < (storeCode s).size from hj)
    exact entry.temporarySeparate _ (by simp [code]) _ text (eq ▸ inside)
  · intro hit
    have high := hit.2
    change (sitePC s.pc 17).toNat < (storeTarget s.pc).toNat + 28 at high
    rw [site_nat entry, store_code_nat entry] at high
    have := entry.calleesBelow
    omega

def adaptStore (e : StoreBE.ARM64.Observation) : Access :=
  ⟨e.fetch, none, e.write.map (fun a => (a, 1))⟩

private theorem store_instruction {base : Address} {s : State} {i : Instr}
    (fetch : (StoreBE.ARM64.program base).fetchMem s.mem s.pc = some i)
    (leaf : (StoreBE.ARM64.observation (StoreBE.ARM64.program base) s).leaf = true) :
    i ∈ StoreBE.ARM64.instructions := by
  simpa [StoreBE.ARM64.observation, fetch] using leaf

private theorem store_exec_agrees (base target : Address) (s : State) {i : Instr}
    (member : i ∈ StoreBE.ARM64.instructions) :
    (program base).evalInst i s = (StoreBE.ARM64.program target).evalInst i s := by
  simp only [StoreBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem store_observe {base : Address} {s : State} {i : Instr}
    (fetch : (StoreBE.ARM64.program base).fetchMem s.mem s.pc = some i)
    (leaf : (StoreBE.ARM64.observation (StoreBE.ARM64.program base) s).leaf = true) :
    observe s i = adaptStore (StoreBE.ARM64.observation (StoreBE.ARM64.program base) s) := by
  have inside : i ∈ StoreBE.ARM64.instructions := by
    simpa [StoreBE.ARM64.observation, fetch] using leaf
  simp only [StoreBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [adaptStore, StoreBE.ARM64.observation, fetch] <;> rfl

theorem inline_store {s a b : State} {n : Nat} {trace : List StoreBE.ARM64.Observation} (entry : Entry s)
    (run : StoreBE.ARM64.Retires (StoreBE.ARM64.program (storeTarget s.pc)) n trace a b)
    (safe : ∀ e ∈ trace, e.leaf = true ∧ ∀ i < 4, (storeCode s).Contains (e.fetch + BitVec.ofNat 64 i)) :
    Replay s.pc (returnPC s) a (trace.map adaptStore) b := by
  induction run with
  | refl => exact .done _
  | @step a b final n tail native rest ih =>
    obtain ⟨leaf, permit⟩ := safe _ List.mem_cons_self
    have point := permit 0 (by decide)
    change (storeCode s).Contains (a.pc + BitVec.ofNat 64 0) at point
    have inText : (storeCode s).Contains a.pc := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using point
    have outside : a.pc ≠ returnPC s := fun eq => entry.returnOutside _ (by simp [code]) (eq ▸ inText)
    cases native with
    | exec running opcode =>
      simp only [List.map_cons, ← store_observe opcode leaf]
      refine .next running outside opcode ?_
      rw [store_exec_agrees _ _ _ (store_instruction opcode leaf)]
      exact ih (fun e h => safe e (List.mem_cons_of_mem _ h))
    | halt_unmapped _ noFetch _ =>
      simp [StoreBE.ARM64.observation, noFetch] at leaf
    | extern _ hook _ _ => contradiction
    | extern_fault _ hook _ => contradiction

def idBytes (s : State) : List (BitVec 8) :=
  StoreBE.ethlibEncode (requestIdValue s) 8
def afterStoreMemory (s : State) : Memory := (initialPrefix s).writeBytes (source s + 1#64) (idBytes s)

structure StoreDone (s t : State) : Prop where
  cursor : Cursor s 17 t
  scratchReg : t.readReg64 (g 28) = scratch s
  requestReg : t.readReg64 (g 19) = request s
  ptr : t.readReg64 (g 20) = source s + 1#64
  contents : t.mem = afterStoreMemory s

def storeTrace (s : State) : List StoreBE.ARM64.Observation :=
  StoreBE.ARM64.publicTrace (storeTarget s.pc) (source s + 1#64) 8

private theorem trace_code_offset {base ptr : Address} {n : Nat} {e : StoreBE.ARM64.Observation}
    (seen : e ∈ StoreBE.ARM64.publicTrace base ptr n) :
    ∃ i : Fin 7, e.fetch = base + BitVec.ofNat 64 (4 * i.val) := by
  have loop (k : Nat) (p : Address) (h : e ∈ StoreBE.ARM64.loopTrace base k p) :
      ∃ i : Fin 7, e.fetch = base + BitVec.ofNat 64 (4 * i.val) := by
    induction k generalizing p with
    | zero =>
      simp only [StoreBE.ARM64.loopTrace, StoreBE.ARM64.returnSites, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨6, rfl⟩
    | succ k ih =>
      rw [StoreBE.ARM64.loopTrace, List.mem_append] at h
      rcases h with first | tail
      · simp only [StoreBE.ARM64.storeSite, List.mem_cons, List.not_mem_nil, or_false] at first
        rcases first with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · exact ih _ tail
  simp only [StoreBE.ARM64.publicTrace, List.mem_cons] at seen
  rcases seen with rfl | rest
  · exact ⟨0, (BitVec.add_zero _).symm⟩
  · exact loop n ptr rest

theorem call_store {s a : State} (callee : CheckedStore) (entry : Entry s) (ready : StoreReady s a) :
    ∃ t, StoreBE.ARM64.Entry (storeTarget s.pc) (storeChild s.pc a) ∧
      StoreBE.ARM64.Call (storeTarget s.pc) (storeChild s.pc a) t 43 (storeTrace s) ∧
      Replay s.pc (returnPC s) a (plain s.pc 16 :: (storeTrace s).map adaptStore) t ∧ StoreDone s t ∧
      TraceGranted s (plain s.pc 16 :: (storeTrace s).map adaptStore) := by
  let child := storeChild s.pc a
  have permit := store_input entry ready
  have len : (child.readReg64 .x2).toNat = 8 := by
    change (a.readReg64 .x2).toNat = _
    rw [ready.size]
    rfl
  have ptr : child.readReg64 .x0 = source s + 1#64 := ready.dst
  have inValue : child.readReg64 .x1 = requestIdValue s := ready.identifier
  have link : child.readReg64 .lr = sitePC s.pc 17 := rfl
  obtain ⟨t, native, _, memory, returned, stack, running, _⟩ := StoreBE.ARM64.fetchedCall_effect
    permit.loaded permit.running permit.atEntry permit.length permit.writable
  rw [len, ptr] at native memory
  have complete : StoreBE.ARM64.Call (storeTarget s.pc) child t 43 (storeTrace s) := by
    refine ⟨native, returned, ?_⟩
    intro e seen eq
    have h := trace_code_offset seen
    obtain ⟨i, exactPc⟩ := h
    apply permit.returnOutside
    rw [← eq, exactPc]
    exact offset_in (store_code_valid entry) (show 4 * i.val < 28 by have := i.isLt; omega)
  have grants := (callee.memorySafety (storeTarget s.pc) child t 43 _ permit complete).1
  have written := (callee.memorySafety (storeTarget s.pc) child t 43 _ permit complete).2.1
  have abi := callee.abi (storeTarget s.pc) child t 43 _ permit complete
  have frame : CoreFrame s t := by
    have inherited : CoreFrame s child := ready.cursor.frame.trans (core_write a 30 _ _ (by decide))
    refine inherited.trans ⟨?_, ?_⟩
    · have eq : ambient (StoreBE.ARM64.keptState t) = ambient (StoreBE.ARM64.keptState child) :=
        congrArg ambient abi.1
      exact eq
    · intro r preserved
      apply StoreBE.ARM64.kept_gpr abi.1
      intro bad
      rcases bad with rfl | rfl | rfl <;> contradiction
  have mem : t.mem = (initialPrefix s).writeBytes (source s + 1#64) (idBytes s) := by
    rw [memory, inValue, ← StoreBE.ethlibEncode_eq_encode]
    exact congrArg (fun m : Memory => m.writeBytes (source s + 1#64) (idBytes s)) ready.contents
  have memFrame : MemFrame s t.mem := by
    rw [mem, ← ready.contents]
    apply ready.cursor.mem.writeBytes
    intro j hj
    refine .inr (.inr (.inl (temporary_point entry 1 8 j (by decide) ?_)))
    simpa [idBytes] using hj
  have path := (store_branch entry ready).append (inline_store entry native (fun e he =>
    ⟨(grants e he).1, (grants e he).2.2⟩))
  have kept (r : BitVec 5) (h : ¬ (r = 0#5 ∨ r = 3#5 ∨ r = 4#5)) (other : r ≠ 30#5) :
      t.readReg64 (.gpr r) = a.readReg64 (.gpr r) :=
    (StoreBE.ARM64.kept_gpr abi.1 r h).trans (Discv5.Model.NodeCount.ARM64.write_other _ _ _ _ _ other)
  have safe : TraceGranted s ((storeTrace s).map adaptStore) := by
    intro ev seen
    rcases List.mem_map.mp seen with ⟨localEv, found, rfl⟩
    obtain ⟨j, pc⟩ := trace_code_offset found
    refine ⟨?_, fun i hi => ⟨storeCode s, by simp [code], (grants localEv found).2.2 i hi⟩,
      by simp [adaptStore], ?_⟩
    · change s.mem.canExec localEv.fetch 4 = true
      rw [pc]
      exact (entry.storeImage j).2.1
    · intro a width write i hi
      cases eq : localEv.write with
      | none => simp [adaptStore, eq] at write
      | some address =>
        have pair : (address, 1) = (a, width) := Option.some.inj (by simpa only [adaptStore, eq, Option.map_some] using write)
        injection pair with addrEq widthEq
        subst a
        subst width
        have zero : i = 0 := by omega
        subst i
        simp only [BitVec.add_zero]
        have hit := written address (List.mem_filterMap.mpr ⟨localEv, found, eq⟩)
        change (Region.mk (child.readReg64 .x0) (child.readReg64 .x2).toNat).Contains address at hit
        rw [ptr, len] at hit
        obtain ⟨idx, fit, pos⟩ := MsgFinish.ARM64.within_of_contains hit
        change idx < 8 at fit
        subst address
        refine ⟨.inr (.inr (.inl (temporary_point entry 1 8 idx (by decide) fit))), ?_⟩
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        exact write_subrange _ _ 37 _ _ entry.temporaryWrite (show 1 + idx + 1 ≤ 37 by omega)
  exact ⟨t, permit, complete, path, ⟨⟨returned.trans link, running, memFrame, stack.trans ready.cursor.sp, frame⟩,
    (kept 28 (by decide) (by decide)).trans ready.scratchReg, (kept 19 (by decide) (by decide)).trans ready.requestReg,
    (kept 20 (by decide) (by decide)).trans ready.ptr, mem⟩, grants_cons (grant_plain entry 16) safe⟩

end Discv5.RequestMessage.ARM64
