import Proofs.Discv5RLPBytesEthLib
import Proofs.Discv5RLPBytesARM64
import Proofs.Discv5ReqidOutARM64Prepare
import Proofs.Discv5ReqidOutARM64Restore
import Requirements.Discv5RLPBytesARM64

namespace Discv5.ReqidOut.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Copy.ARM64 (writeBytes_allPerm)
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)

set_option maxRecDepth 4096

def childState (initial s : State) : State :=
  writeAt s 30 (sitePC initial.pc 13) (target initial.pc)

def callEvent (s : State) : Access := ⟨sitePC s.pc 12, none, none⟩

theorem branch {initial s : State} (entry : Entry initial) (cursor : Cursor initial 12 s) :
    Replay initial.pc (returnPC initial) s [callEvent initial] (childState initial s) := by
  apply cursor.instruction entry
  · change writeAt s 30 (s.pc + 4#64) (s.pc + (-13120#64)) = _
    rw [cursor.pc, site_add initial.pc 12 13 4#64 rfl]
    have pc : sitePC initial.pc 12 + (-13120#64) = target initial.pc := by
      unfold sitePC target
      rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    rw [pc]
    rfl
  · exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

structure ChildArgs (initial s : State) : Prop where
  dst : RLPBytes.ARM64.dst (childState initial s) = destination initial
  src : RLPBytes.ARM64.src (childState initial s) = source initial
  len : RLPBytes.ARM64.length (childState initial s) = length initial
  bytes : RLPBytes.ARM64.dataBytes (childState initial s) = identifier initial
  encoded : RLPBytes.ARM64.result (childState initial s) = encoded initial

theorem child_args {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 12 s) (args : Arguments initial s) : ChildArgs initial s := by
  have dst : RLPBytes.ARM64.dst (childState initial s) = destination initial :=
    (write_other s 30 0 _ _ (by decide)).trans args.dest
  have src : RLPBytes.ARM64.src (childState initial s) = source initial :=
    (write_other s 30 1 _ _ (by decide)).trans args.src
  have len : RLPBytes.ARM64.length (childState initial s) = length initial :=
    (write_other s 30 2 _ _ (by decide)).trans args.len
  have mem : (childState initial s).mem = spilled initial := cursor.mem
  have bytes : RLPBytes.ARM64.dataBytes (childState initial s) = identifier initial := by
    unfold RLPBytes.ARM64.dataBytes
    rw [mem, src, len]
    exact identifier_spill entry
  exact ⟨dst, src, len, bytes, congrArg RLPBytes.reference bytes⟩

theorem child_input {initial s : State} (args : ChildArgs initial s) :
    RLPBytes.ARM64.input (childState initial s) = input initial := by
  unfold RLPBytes.ARM64.input input
  rw [args.src, args.len]

theorem child_output {initial s : State} (args : ChildArgs initial s) :
    RLPBytes.ARM64.output (childState initial s) = output initial := by
  unfold RLPBytes.ARM64.output output
  rw [args.dst, args.encoded]

theorem childEntry {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 12 s) (args : ChildArgs initial s) :
    RLPBytes.ARM64.Entry (childState initial s) := by
  let t := childState initial s
  have pc : t.pc = target initial.pc := rfl
  have memory : t.mem = spilled initial := cursor.mem
  have code : RLPBytes.ARM64.code t = calleeCode initial := rfl
  have link : RLPBytes.ARM64.continuation t = sitePC initial.pc 13 :=
    write_same s 30 _ _ (by decide)
  have liveCode := caller_image_after_pushes entry (bytes := savedBytes initial 6)
    (by rw [saved_length]; decide) 13
  have inputSame : RLPBytes.ARM64.input t = input initial := child_input args
  have outputSame : RLPBytes.ARM64.output t = output initial := child_output args
  refine ⟨cursor.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc, memory]
    exact callee_image_after_spill entry
  · rw [inputSame]
    exact input_valid entry
  · rw [outputSame]
    exact Nat.le_of_lt (output_nowrap entry)
  · rw [outputSame]
    exact output_nowrap entry
  · rw [code]
    exact callee_valid entry
  · rw [code, outputSame]
    exact entry.outputCode _ (by simp)
  · rw [inputSame, outputSame]
    exact input_output entry
  · rw [inputSame, memory]
    intro i hi
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ (entry.inputRead i hi)
  · rw [outputSame, memory]
    intro i hi
    unfold spilled Memory.canWrite
    rw [writeBytes_allPerm]
    exact entry.outputWrite i hi
  · change s.sp.toNat % 16 = 0
    rw [cursor.sp]
    exact stack_aligned entry
  · rw [link]
    exact liveCode.1
  · rw [link, code]
    intro hit
    have bad : (sitePC initial.pc 13).toNat < (target initial.pc).toNat + 128 := hit.2
    have valid := entry.callerValid
    change initial.pc.toNat + 80 ≤ 2^64 at valid
    have lower := entry.calleeBelow
    have here : (sitePC initial.pc 13).toNat = initial.pc.toNat + 52 := by
      change (initial.pc + 52#64).toNat = _
      rw [BitVec.toNat_add]
      change (initial.pc.toNat + 52) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [here, target_nat entry] at bad
    omega
  · rw [link, memory]
    exact liveCode.2.1

def adapt (e : RLPBytes.ARM64.Access) : Access :=
  ⟨e.pc, e.read.map (fun a => (a, 1)), e.write.map (fun w => (w.1, 1))⟩

set_option maxHeartbeats 500000 in
private theorem observe_child (s : State) (i : Instr) (listed : i ∈ RLPBytes.ARM64.instructions) :
    observe s i = adapt (RLPBytes.ARM64.observe i s) := by
  simp only [RLPBytes.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp [observe, adapt, RLPBytes.ARM64.observe, evalAddrMode]

theorem inline_rlp {initial s t : State} {trace : List RLPBytes.ARM64.Access}
    (entry : Entry initial)
    (run : RLPBytes.ARM64.Retires (target initial.pc) s trace t)
    (inside : ∀ ev ∈ trace, (calleeCode initial).Contains ev.pc) :
    Replay initial.pc (returnPC initial) s (trace.map adapt) t := by
  induction run with
  | done => exact .done _
  | @next before after final tail i live fetched member retired _ _ _ ih =>
    have pc : (calleeCode initial).Contains before.pc := inside (RLPBytes.ARM64.observe i before) (by simp)
    have next := ih (fun ev h => inside ev (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, ← observe_child before i member]
    exact .next live (fun eq => entry.returnOutside _ (by simp) (eq ▸ pc)) fetched (retired.symm ▸ next)

private theorem child_core {s t : State} (kept : RLPBytes.ARM64.Preserves s t) : CoreFrame s t := by
  have frame := congrArg ARM64.ambient kept.ambient
  refine ⟨frame, ?_⟩
  intro r keep
  have bound : 8 ≤ r.toNat := by
    apply Nat.le_of_not_gt
    intro small
    have values : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨
        r.toNat = 4 ∨ r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 := by omega
    rcases values with eq | eq | eq | eq | eq | eq | eq | eq
    · have same : r = 0#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at keep
      contradiction
    · have same : r = 1#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at keep
      contradiction
    · have same : r = 2#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at keep
      contradiction
    · have same : r = 3#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at keep
      contradiction
    · have same : r = 4#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at keep
      contradiction
    · have same : r = 5#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at keep
      contradiction
    · have same : r = 6#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at keep
      contradiction
    · have same : r = 7#5 := BitVec.eq_of_toNat_eq eq
      rw [same] at keep
      contradiction
  by_cases xzr : r = 31#5
  · subst r
    rfl
  · simpa only [State.readReg64, show (r == 31#5) = false from beq_eq_false_iff_ne.mpr xzr,
      Bool.false_eq_true, if_false] using kept.registers r bound

theorem checked_call {initial s : State} (callee : RLPBytes.ARM64.EqualStatement)
    (entry : Entry initial) (cursor : Cursor initial 12 s) (args : ChildArgs initial s) :
    ∃ t trace, RLPBytes.ARM64.Completed (childState initial s) t trace ∧
      Replay initial.pc (returnPC initial) s ([callEvent initial] ++ trace.map adapt) t ∧
      AfterCursor initial 13 t ∧ t.readReg64 .x0 = endPointer (destination initial) (identifier initial) ∧
      trace.length ≤ 51 + 5 * (length initial).toNat := by
  let child := childState initial s
  have entered := childEntry entry cursor args
  obtain ⟨t, trace, completed, bound, _, _⟩ := callee.termination child entered
  obtain ⟨pc, sp, live, kept⟩ := callee.abi child t trace entered completed
  obtain ⟨bytes, encodedBytes, written, result⟩ := callee.reference child t trace entered completed
  have fits : (RLPBytes.ARM64.dataBytes child).length < 2^64 := by
    rw [RLPBytes.ARM64.data_length child]
    exact (RLPBytes.ARM64.length child).isLt
  have bytesEq : bytes = RLPBytes.ARM64.result child :=
    Except.ok.inj (encodedBytes.symm.trans (Discv5.RLPBytes.ethlib_equivalent _ fits))
  subst bytes
  obtain ⟨granted, _⟩ := callee.memorySafety child t trace entered completed
  have inside : ∀ ev ∈ trace, (calleeCode initial).Contains ev.pc := by
    intro ev member
    have hit := (granted ev member).1 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hit
    exact hit
  have run := (branch entry cursor).append (inline_rlp entry completed.1 inside)
  have memory : child.mem = spilled initial := cursor.mem
  have finalMem : t.mem = outputMemory initial := by
    rw [written, memory, child_output args, args.encoded]
    rfl
  have finalPC : t.pc = sitePC initial.pc 13 := pc.trans (write_same s 30 _ _ (by decide))
  have out : t.readReg64 .x0 = endPointer (destination initial) (identifier initial) := by
    rw [result, child_output args, args.encoded]
    rfl
  have frame := cursor.frame.trans ((core_write s 30 _ _ rfl).trans (child_core kept))
  rw [args.len] at bound
  exact ⟨t, trace, completed, run, ⟨finalPC, live, finalMem, sp.trans cursor.sp, frame⟩, out, bound⟩

end Discv5.ReqidOut.ARM64
