import Proofs.Discv5MsgFinishARM64Header

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read_from_byte_grants)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other write_same)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def payloadStart (s : State) : Address :=
  headerAddress s + BitVec.ofNat 64 (header (length s)).length

theorem payload_offset {s : State} :
    payloadStart s = destination s + BitVec.ofNat 64 (25 + (header (length s)).length) := by
  unfold payloadStart headerAddress typeAddress
  rw [BitVec.add_assoc, BitVec.add_assoc]
  change destination s + (BitVec.ofNat 64 24 + (BitVec.ofNat 64 1 + BitVec.ofNat 64 _)) = _
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]

private theorem payload_fit {s : State} :
    25 + (header (length s)).length + (length s).toNat ≤ (output s).size := by
  exact Nat.le_refl _

structure CopyArgs (initial s : State) : Prop where
  cursor : Cursor initial 27 s
  dest : s.readReg64 .x0 = payloadStart initial
  src : s.readReg64 .x1 = source initial
  len : s.readReg64 .x2 = length initial
  messageReg : s.readReg64 (.gpr 21) = destination initial
  memory : s.mem = (initialized initial).writeBytes (headerAddress initial) (header (length initial))

theorem prepare_copy {initial s : State} (entry : Entry initial) (after : AfterHeader initial s) :
    ∃ t, Replay initial.pc (returnPC initial) s
      [plain initial.pc 24, plain initial.pc 25, plain initial.pc 26] t ∧ CopyArgs initial t := by
  obtain ⟨h24, c25⟩ := after.cursor.constantAt (j := 25) entry 1 11016 (by decide) (by decide) rfl rfl
  let u := writeAt s 1 11016 (sitePC initial.pc 25)
  have at25 : Cursor initial 25 u := c25
  obtain ⟨h25, c26⟩ := at25.addRegsAt (j := 26) entry 1 28 1 (by decide) rfl rfl
  let v := writeAt u 1 (source initial) (sitePC initial.pc 26)
  have address : u.readReg64 (.gpr 28) + u.readReg64 (.gpr 1) = source initial := by
    change u.readReg64 (.gpr 28) + u.readReg64 (.gpr 1) = _
    rw [write_other _ 1 28 _ _ (by decide), write_same _ 1 _ _ (by decide), after.scratchReg]
    rfl
  rw [address] at c26 h25
  have at26 : Cursor initial 26 v := c26
  obtain ⟨h26, c27⟩ := at26.moveAt (j := 27) entry 2 20 (by decide) (by decide) rfl rfl
  have len : v.readReg64 (.gpr 20) = length initial := by
    unfold v u
    rw [write_other _ 1 20 _ _ (by decide), write_other _ 1 20 _ _ (by decide)]
    exact after.lengthReg
  rw [len] at h26 c27
  refine ⟨_, h24.append (h25.append h26), c27, ?_, ?_, ?_, ?_, after.memory⟩
  · change (writeAt v 2 (length initial) (sitePC initial.pc 27)).readReg64 (.gpr 0) = _
    rw [write_other _ 2 0 _ _ (by decide)]
    change v.readReg64 (.gpr 0) = _
    unfold v u
    rw [write_other _ 1 0 _ _ (by decide), write_other _ 1 0 _ _ (by decide)]
    exact after.out
  · change (writeAt v 2 (length initial) (sitePC initial.pc 27)).readReg64 (.gpr 1) = _
    rw [write_other _ 2 1 _ _ (by decide)]
    exact write_same _ 1 _ _ (by decide)
  · exact write_same _ 2 _ _ (by decide)
  · change (writeAt v 2 (length initial) (sitePC initial.pc 27)).readReg64 (.gpr 21) = _
    rw [write_other _ 2 21 _ _ (by decide)]
    change v.readReg64 (.gpr 21) = _
    unfold v u
    rw [write_other _ 1 21 _ _ (by decide), write_other _ 1 21 _ _ (by decide)]
    exact after.messageReg

def copyInput (initial s : State) : State :=
  enterChild s (sitePC initial.pc 28) (copyTarget initial.pc)

private theorem copy_branch {initial s : State} (entry : Entry initial) (args : CopyArgs initial s) :
    Replay initial.pc (returnPC initial) s [plain initial.pc 27] (copyInput initial s) := by
  apply direct_call (j := 28) entry args.cursor _ (-9452#64) rfl rfl
  change initial.pc + 108#64 + (-9452#64) = initial.pc - 9344#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

private theorem copy_dest {initial s : State} (args : CopyArgs initial s) :
    Copy.ARM64.destination (copyInput initial s) = payloadStart initial :=
  (write_other s 30 0 _ _ (by decide)).trans args.dest

private theorem copy_src {initial s : State} (args : CopyArgs initial s) :
    Copy.ARM64.source (copyInput initial s) = source initial :=
  (write_other s 30 1 _ _ (by decide)).trans args.src

private theorem copy_len {initial s : State} (args : CopyArgs initial s) :
    Copy.ARM64.size (copyInput initial s) = (length initial).toNat :=
  congrArg BitVec.toNat ((write_other s 30 2 _ _ (by decide)).trans args.len)

private theorem copy_link (initial s : State) :
    Copy.ARM64.continuation (copyInput initial s) = sitePC initial.pc 28 :=
  write_same s 30 _ _ (by decide)

private theorem copy_out {initial : State} (entry : Entry initial) :
    (Region.mk (payloadStart initial) (length initial).toNat).Valid := by
  rw [payload_offset]
  exact output_slice entry _ _ payload_fit

private theorem copy_entry {initial s : State} (entry : Entry initial) (args : CopyArgs initial s) :
    Copy.ARM64.Entry (copyInput initial s) := by
  let child := copyInput initial s
  have frame : MemFrame initial child.mem := args.cursor.mem
  have back := caller_link_exec entry frame 28
  refine ⟨⟨⟨copy_live entry frame, args.cursor.live, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩,
    copy_code_valid entry, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬Copy.ARM64.Within (copyTarget initial.pc) 48 (Copy.ARM64.continuation child)
    rw [copy_link]
    intro hit
    have inside := (within_implies_contains (copy_code_valid entry) hit).2
    change (sitePC initial.pc 28).toNat < (copyTarget initial.pc).toNat + 48 at inside
    rw [site_toNat entry, copy_target_nat entry] at inside
    omega
  · change child.mem.canWrite (Copy.ARM64.destination child) (Copy.ARM64.size child) = true
    rw [copy_dest args, copy_len args, payload_offset]
    exact output_grant entry frame _ _ payload_fit
  · change child.mem.canRead (Copy.ARM64.source child) (Copy.ARM64.size child) = true
    rw [copy_src args, copy_len args]
    exact frame.read _ _ (read_from_byte_grants _ _ _ entry.inputRead)
  · intro a inside
    have byCode := within_implies_contains (copy_code_valid entry) inside
    change ¬Copy.ARM64.Within (Copy.ARM64.destination child) (Copy.ARM64.size child) a
    rw [copy_dest args, copy_len args]
    intro hit
    have byDst := within_implies_contains (copy_out entry) hit
    rw [payload_offset] at byDst
    exact entry.outputCode _ (by simp [code]) a byCode (output_slice_sub entry _ _ payload_fit byDst)
  · intro a sourceHit
    change Copy.ARM64.Within (Copy.ARM64.source child) (Copy.ARM64.size child) a at sourceHit
    change ¬Copy.ARM64.Within (Copy.ARM64.destination child) (Copy.ARM64.size child) a
    rw [copy_src args, copy_len args] at sourceHit
    rw [copy_dest args, copy_len args]
    intro destHit
    have byDst := within_implies_contains (copy_out entry) destHit
    rw [payload_offset] at byDst
    exact input_output_disjoint entry a (within_implies_contains (input_valid entry) sourceHit)
      (output_slice_sub entry _ _ payload_fit byDst)
  · rw [copy_src args, copy_len args]
    exact input_valid entry
  · rw [copy_dest args, copy_len args]
    exact copy_out entry
  · change s.sp.toNat % 16 = 0
    rw [args.cursor.sp]
    exact stack_aligned entry
  · rw [copy_link]
    exact back.1
  · rw [copy_link]
    exact back.2

def adaptCopy (e : Copy.ARM64.Observation) : Access := ⟨e.pc, e.read, e.write⟩

def copyTrace (s : State) : List Access :=
  (Copy.ARM64.callTrace (copyTarget s.pc) (payloadStart s) (source s) (length s).toNat).map adaptCopy

private theorem observe_copy (s : State) (i : Instr) (member : i ∈ Copy.ARM64.instructions) :
    observe s i = adaptCopy (Copy.ARM64.observe s i) := by
  simp only [Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eval_copy (caller child : Address) (s : State) (i : Instr)
    (member : i ∈ Copy.ARM64.instructions) :
    (program caller).evalInst i s = (Copy.ARM64.program child).evalInst i s := by
  simp only [Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem inline_copy {caller base inner stop : Address} {s t : State} {trace : List Copy.ARM64.Observation}
    (run : Copy.ARM64.Replay base inner s trace t)
    (inside : ∀ e ∈ trace, e.instruction ∈ Copy.ARM64.instructions ∧ e.pc ≠ stop) :
    Replay caller stop s (trace.map adaptCopy) t := by
  induction run with
  | done => exact .done _
  | @next u final i tail live _ fetched rest ih =>
    let event := Copy.ARM64.observe u i
    have current := inside event List.mem_cons_self
    have after := ih (fun e listed => inside e (List.mem_cons_of_mem _ listed))
    have atPC : event.pc = u.pc := by
      unfold event Copy.ARM64.observe
      split <;> rfl
    have inst : event.instruction = i := by
      unfold event Copy.ARM64.observe
      split <;> rfl
    have noStop : u.pc ≠ stop := atPC ▸ current.2
    have listed : i ∈ Copy.ARM64.instructions := inst ▸ current.1
    have path : Replay caller stop u (observe u i :: tail.map adaptCopy) final :=
      .next live noStop fetched ((eval_copy caller base u i listed).symm ▸ after)
    simpa only [List.map_cons, observe_copy _ _ listed] using path

theorem readBytes_cells (a b : Memory) (address : Address) (n : Nat)
    (same : ∀ v, Copy.ARM64.Within address n v → a.cells v = b.cells v) :
    Copy.ARM64.readBytes a address n = Copy.ARM64.readBytes b address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    simp only [Copy.ARM64.readBytes, List.cons.injEq]
    refine ⟨?_, ih _ ?_⟩
    · unfold Memory.read8
      rw [same address ⟨0, by omega, by simp⟩]
    · intro v hit
      apply same
      simpa only [Nat.add_comm 1 n] using Discv5.Zero.ARM64.Within.suffix (m := 1) hit

structure AfterCopy (initial s : State) : Prop where
  cursor : Cursor initial 28 s
  dest : s.readReg64 .x0 = payloadStart initial + BitVec.ofNat 64 (length initial).toNat
  messageReg : s.readReg64 (.gpr 21) = destination initial
  memory : s.mem = ((initialized initial).writeBytes (headerAddress initial) (header (length initial))).writeBytes
    (payloadStart initial) (readPayload initial)

private theorem execute_from_bytes (m : Memory) (a : Address) (n : Nat)
    (perm : ∀ j < n, m.canExec (a + BitVec.ofNat 64 j) 1 = true) :
    m.canExec a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have front := perm 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at front
    have rest := ih (a + 1#64) (fun j inside => by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact perm _ (by omega))
    unfold Memory.canExec at *
    rw [show n + 1 = 1 + n by omega, Discv5.Zero.ARM64.allPerm_split (p := 1)]
    rw [front, rest]
    rfl

theorem call_copy {initial s : State} (callee : CheckedCopy) (entry : Entry initial) (args : CopyArgs initial s) :
    ∃ t, Replay initial.pc (returnPC initial) s (plain initial.pc 27 :: copyTrace initial) t ∧
      AfterCopy initial t ∧ (∀ e ∈ copyTrace initial, Granted initial e) := by
  let child := copyInput initial s
  have grant : Copy.ARM64.Entry child := copy_entry entry args
  obtain ⟨t, run, pc, kept, mem, ptr⟩ := Copy.ARM64.wholeCall grant.cursor rfl
  have live := (Copy.ARM64.kept_status kept).trans grant.cursor.live.running
  have done : Copy.ARM64.Completed child t _ := ⟨run, pc, live⟩
  have checked := callee.reference child t _ grant done
  have safe := (callee.memorySafety child t _ grant done).1
  have abi := callee.abi child t _ grant done
  have inside (e : Copy.ARM64.Observation)
      (seen : e ∈ Copy.ARM64.callTrace child.pc (child.readReg64 .x0) (child.readReg64 .x1) (Copy.ARM64.size child)) :
      e.instruction ∈ Copy.ARM64.instructions ∧ e.pc ≠ returnPC initial := by
    have permit := safe e seen
    refine ⟨permit.1, ?_⟩
    intro bad
    have hit := (permit.2.1 0 (by decide)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hit
    exact entry.returnOutside _ (by simp [code]) (bad ▸ within_implies_contains (copy_code_valid entry) hit)
  have adapted := inline_copy (caller := initial.pc) run inside
  have trace : (Copy.ARM64.callTrace child.pc (child.readReg64 .x0) (child.readReg64 .x1)
      (Copy.ARM64.size child)).map adaptCopy = copyTrace initial := by
    change (Copy.ARM64.callTrace (copyTarget initial.pc) (Copy.ARM64.destination child)
      (Copy.ARM64.source child) (Copy.ARM64.size child)).map adaptCopy = _
    rw [copy_dest args, copy_src args, copy_len args]
    rfl
  have grants (e : Access) (listed : e ∈ copyTrace initial) : Granted initial e := by
    rw [← trace] at listed
    obtain ⟨nativeEvent, seen, rfl⟩ := List.mem_map.mp listed
    have allowed := safe nativeEvent seen
    refine ⟨execute_from_bytes _ _ 4 (fun j hj => (args.cursor.mem.execute _ _).symm ▸ (allowed.2.1 j hj).2),
      ?_, ?_, ?_⟩
    · intro j hj
      exact ⟨copyCode initial, by simp [code], within_implies_contains (copy_code_valid entry) (allowed.2.1 j hj).1⟩
    · intro addr width access j hj
      have hit := (allowed.2.2.1 addr width access j hj).1
      rw [copy_src args, copy_len args] at hit
      obtain ⟨k, hk, eq⟩ := hit
      refine ⟨.inl (within_implies_contains (input_valid entry) ⟨k, hk, eq⟩), ?_⟩
      rw [eq]
      exact entry.inputRead k hk
    · intro addr width access j hj
      have hit := allowed.2.2.2 addr width access j hj
      have within := hit.1
      rw [copy_dest args, copy_len args] at within
      have place := within_implies_contains (copy_out entry) within
      rw [payload_offset] at place
      exact ⟨.inl (output_slice_sub entry _ _ payload_fit place),
        (args.cursor.mem.write _ _).symm ▸ hit.2⟩
  rw [trace] at adapted
  have data : Copy.ARM64.readBytes child.mem (source initial) (length initial).toNat = readPayload initial := by
    apply readBytes_cells
    intro a hit
    have loan := within_implies_contains (input_valid entry) hit
    exact args.cursor.mem.outside a (entry.separateStack _ (by simp) _ loan)
      (input_output_disjoint entry a loan)
  change t.mem = child.mem.writeBytes (Copy.ARM64.destination child)
    (Copy.ARM64.readBytes child.mem (Copy.ARM64.source child) (Copy.ARM64.size child)) at mem
  rw [copy_dest args, copy_src args, copy_len args, data] at mem
  have memFrame : MemFrame initial t.mem := by
    rw [mem, payload_offset]
    apply args.cursor.mem.writeBytes
    intro i hi
    change i < (Copy.ARM64.readBytes initial.mem (source initial) (length initial).toNat).length at hi
    rw [Copy.ARM64.readBytes_length] at hi
    exact .inr (output_point entry _ _ i payload_fit hi)
  have registers (r : BitVec 5) (high : 4 ≤ r.toNat) :
      t.readReg64 (.gpr r) = child.readReg64 (.gpr r) := by
    change (if r == 31#5 then 0 else t.regs.read r) = (if r == 31#5 then 0 else child.regs.read r)
    have holds := congrArg (fun st : State => st.regs.read r) abi.2
    change (if r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 then 0 else t.regs.read r) =
      (if r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 then 0 else child.regs.read r) at holds
    have notScratch : ¬(r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5) := by
      intro h
      rcases h with rfl | rfl | rfl | rfl <;> contradiction
    rw [if_neg notScratch, if_neg notScratch] at holds
    rw [holds]
  have childFrame : CoreFrame s child := core_write s 30 _ _ (by decide)
  have finalFrame : CoreFrame child t := by
    refine ⟨?_, ?_⟩
    · change ambient (Copy.ARM64.kept t) = ambient (Copy.ARM64.kept child)
      exact congrArg ambient abi.2
    intro r stable
    apply registers
    have possible : ∀ q : BitVec 5, clobbered q = false → 4 ≤ q.toNat := by decide +kernel
    exact possible r stable
  have dst : t.readReg64 .x0 = payloadStart initial + BitVec.ofNat 64 (length initial).toNat := by
    have result := checked.1
    rw [copy_dest args, copy_len args] at result
    exact result
  exact ⟨t, (copy_branch entry args).append adapted,
    ⟨⟨pc.trans (copy_link initial s), live, memFrame,
      (congrArg State.sp abi.2).trans args.cursor.sp,
      args.cursor.frame.trans (childFrame.trans finalFrame)⟩, dst,
    (registers 21 (by decide)).trans ((write_other s 30 21 _ _ (by decide)).trans args.messageReg),
    mem.trans (congrArg (fun m : Memory => m.writeBytes (payloadStart initial) (readPayload initial)) args.memory)⟩, grants⟩

end Discv5.MsgFinish.ARM64
