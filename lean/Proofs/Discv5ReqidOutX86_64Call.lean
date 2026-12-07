import Proofs.Discv5RLPBytesEthLib
import Proofs.Discv5ReqidOutX86_64Restore

namespace Discv5.ReqidOut.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less call_effect read_write_word offset_in)

set_option maxRecDepth 4096

def childState (initial before : Cpu) : Cpu :=
  (before.push .q (resume initial.rip)).setRip (target initial.rip)

def callEvent (s : Cpu) : Access := ⟨sitePC s.rip 11, 5, none, some (spillAddress s 8, 8)⟩

theorem entered_stack {s t : Cpu} (args : Arguments s t) :
    (childState s t).regs.rsp = spillAddress s 8 := by
  change t.regs.rsp - 8#64 = spillAddress s 8
  rw [args.stack, spill_one_less]

theorem entered_memory {s t : Cpu} (args : Arguments s t) :
    (childState s t).mem = t.mem.writeSize .q (spillAddress s 8) (resume s.rip) := by
  change t.mem.writeSize .q (t.regs.rsp - 8#64) (resume s.rip) = _
  rw [args.stack, spill_one_less]

theorem entered_link {s t : Cpu} (args : Arguments s t) :
    RLPBytes.X86_64.continuation (childState s t) = resume s.rip := by
  unfold RLPBytes.X86_64.continuation
  rw [entered_stack args, entered_memory args, read_write_word]

theorem branch {auth : Authority} {initial s : Cpu} (entry : Entry auth initial)
    (cursor : Cursor initial 11 s) (args : Arguments initial s) :
    Replay initial.rip (continuation initial) s [callEvent initial] (childState initial s) := by
  have destination : canonical (target initial.rip) = true := by
    have canonicalBase := entry.calleeCanonical 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using canonicalBase
  apply cursor.instruction entry
  · have opcode : instructionAt 11 = ⟨.call (.rel (-12357#64)), 5⟩ := rfl
    have canonicalJump : canonical (s.rip + 5#64 + (-12357#64)) = true := by
      rw [cursor.pc, exact_target]
      exact destination
    have returnAddress : sitePC initial.rip 11 + 5#64 = resume initial.rip :=
      site_add initial.rip 11 12 5#64 rfl
    rw [opcode, call_effect s (-12357#64) cursor.live canonicalJump,
      cursor.pc, exact_target, returnAddress]
    rfl
  · change (⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [cursor.pc, args.stack, spill_one_less]
    rfl

structure ChildArgs (initial s : Cpu) : Prop where
  dst : RLPBytes.X86_64.dst (childState initial s) = destination initial
  src : RLPBytes.X86_64.src (childState initial s) = source initial
  len : RLPBytes.X86_64.length (childState initial s) = length initial
  bytes : RLPBytes.X86_64.dataBytes (childState initial s) = identifier initial
  encoded : RLPBytes.X86_64.result (childState initial s) = encoded initial
  frame : StackFrame initial (childState initial s).mem

theorem child_args {auth : Authority} {initial s : Cpu} (entry : Entry auth initial)
    (cursor : Cursor initial 11 s) (args : Arguments initial s) : ChildArgs initial s := by
  have dst : RLPBytes.X86_64.dst (childState initial s) = destination initial := args.dest
  have src : RLPBytes.X86_64.src (childState initial s) = source initial := args.src
  have len : RLPBytes.X86_64.length (childState initial s) = length initial := args.len
  have frame : StackFrame initial (childState initial s).mem :=
    (entered_memory args).symm ▸ cursor.frame.call entry (resume initial.rip)
  have bytes : RLPBytes.X86_64.dataBytes (childState initial s) = identifier initial := by
    unfold RLPBytes.X86_64.dataBytes
    rw [src, len]
    exact identifier_same entry frame.outside
  exact ⟨dst, src, len, bytes, congrArg RLPBytes.reference bytes, frame⟩

theorem child_input {initial s : Cpu} (args : ChildArgs initial s) :
    RLPBytes.X86_64.input (childState initial s) = input initial := by
  unfold RLPBytes.X86_64.input input
  rw [args.src, args.len]

theorem child_output {initial s : Cpu} (args : ChildArgs initial s) :
    RLPBytes.X86_64.output (childState initial s) = output initial := by
  change Region.mk (RLPBytes.X86_64.dst (childState initial s))
    (RLPBytes.X86_64.result (childState initial s)).length = output initial
  rw [args.dst, args.encoded]
  rfl

theorem nested_stack_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (spillAddress s 8).toNat = s.regs.rsp.toNat - 64 := by
  exact BitVec.toNat_sub_of_le entry.stackLower

theorem child_rsp_back {initial s : Cpu} (args : Arguments initial s) :
    (childState initial s).regs.rsp + 8#64 = spillAddress initial 7 := by
  rw [entered_stack args, ← spill_one_less initial 7, BitVec.sub_add_cancel]

theorem nested_inside {s : Cpu}
    {p : Address} (hit : (Region.mk (spillAddress s 8) 8).Contains p) :
    (stack s).Contains p := by
  change (spillAddress s 8).toNat ≤ p.toNat ∧ p.toNat < (spillAddress s 8).toNat + 8 at hit
  change (spillAddress s 8).toNat ≤ p.toNat ∧ p.toNat < (spillAddress s 8).toNat + 64
  omega

theorem resume_nat {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    (resume s.rip).toNat = s.rip.toNat + 37 := by
  have fit := entry.callerCodeValid
  change s.rip.toNat + 52 ≤ 2^64 at fit
  unfold resume
  rw [BitVec.toNat_add]
  change (s.rip.toNat + 37) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem child_entry {auth : Authority} {initial s : Cpu} (entry : Entry auth initial)
    (cursor : Cursor initial 11 s) (raw : Arguments initial s) (args : ChildArgs initial s) :
    RLPBytes.X86_64.Entry auth (childState initial s) := by
  let child := childState initial s
  have code : RLPBytes.X86_64.code child = calleeCode initial := rfl
  have ret : RLPBytes.X86_64.returnSlot child = ⟨spillAddress initial 8, 8⟩ := by
    unfold RLPBytes.X86_64.returnSlot
    rw [entered_stack raw]
  have inputSame := child_input args
  have outputSame := child_output args
  refine {
    live := cursor.live
    loaded := args.frame.outside.callee entry
    codeExtent := callee_valid entry
    inputExtent := ?_
    outputExtent := ?_
    pointerNoWrap := ?_
    stackExtent := ?_
    codeSeparate := ?_
    inputSeparate := ?_
    stackSeparate := ?_
    stackAligned := ?_
    directionClear := ?_
    returnStackCanonical := ?_
    codeCanonical := entry.calleeCanonical
    returnTarget := ?_
    codeExecutable := ?_
    outputWritable := ?_
    inputReadable := ?_
    stackReadable := ?_
    returnOutside := ?_
    returnExecutable := ?_ }
  · rw [inputSame]
    exact input_valid entry
  · rw [outputSame]
    exact Nat.le_of_lt (output_nowrap entry)
  · rw [outputSame]
    exact output_nowrap entry
  · rw [ret]
    change (spillAddress initial 8).toNat + 8 ≤ 2^64
    rw [nested_stack_nat entry]
    have fit := initial.regs.rsp.isLt
    have lower := entry.stackLower
    omega
  · rw [code, outputSame]
    exact entry.outputSeparate _ (by simp)
  · rw [inputSame, outputSame]
    exact input_output entry
  · rw [ret, outputSame]
    intro p stackHit outputHit
    exact entry.stackSeparate (output initial) (by simp) p outputHit (nested_inside stackHit)
  · rw [entered_stack raw, nested_stack_nat entry]
    have aligned := entry.stackAligned
    have lower := entry.stackLower
    omega
  · have df := congrArg (fun x : Cpu => x.flags.df) cursor.stable
    exact df.trans entry.directionClear
  · rw [child_rsp_back raw]
    exact entry.nestedStackCanonical
  · rw [entered_link raw]
    exact site_canonical entry 12
  · rw [code]
    exact entry.calleeExecutable
  · rw [outputSame]
    exact entry.outputWritable
  · rw [inputSame]
    exact entry.inputReadable
  · rw [ret]
    exact fun p inside => entry.stackReadable p (nested_inside inside)
  · rw [code, entered_link raw]
    intro hit
    have upper : (resume initial.rip).toNat < (target initial.rip).toNat + 109 := hit.2
    rw [resume_nat entry, target_nat entry] at upper
    have lower := entry.calleeBelow
    omega
  · rw [entered_link raw]
    exact entry.callerExecutable _ (site_inside entry 12)

def adapt (e : RLPBytes.X86_64.Access) : Access :=
  ⟨e.ip, e.width, e.read, e.write.map (fun w => (w.1, 1))⟩

private theorem observe_child (s : Cpu) (i : Instr) (member : i ∈ RLPBytes.X86_64.instructions) :
    observe s i = adapt (RLPBytes.X86_64.observe i s) := by
  simp only [RLPBytes.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem callee_fetch {auth : Authority} {initial s : Cpu} (entry : Entry auth initial)
    (inCallee : (calleeCode initial).Contains s.rip) :
    fetch initial.rip s = RLPBytes.X86_64.fetch (target initial.rip) s := by
  have upper : s.rip.toNat < (target initial.rip).toNat + 109 := inCallee.2
  rw [target_nat entry] at upper
  have lower := entry.calleeBelow
  have bound := initial.rip.isLt
  have outside : ¬(s.rip - initial.rip).toNat < Image.x86_64.length := by
    change ¬(s.rip - initial.rip).toNat < 52
    rw [BitVec.toNat_sub]
    have exactMod : (2^64 - initial.rip.toNat + s.rip.toNat) % 2^64 =
        2^64 - initial.rip.toNat + s.rip.toNat := by
      apply Nat.mod_eq_of_lt
      omega
    rw [exactMod]
    have low : (target initial.rip).toNat ≤ s.rip.toNat := inCallee.1
    rw [target_nat entry] at low
    omega
  unfold fetch
  rw [if_neg outside]

theorem inline_rlp {auth : Authority} {initial s t : Cpu} {trace : List RLPBytes.X86_64.Access}
    (entry : Entry auth initial) (run : RLPBytes.X86_64.Retires (target initial.rip) s trace t)
    (inside : ∀ ev ∈ trace, (calleeCode initial).Contains ev.ip) :
    Replay initial.rip (continuation initial) s (trace.map adapt) t := by
  induction run with
  | done => exact .done _
  | @next before after final tail i live fetched member retired _ _ _ ih =>
    have pc : (calleeCode initial).Contains before.rip := by
      have eventPc : (RLPBytes.X86_64.observe i before).ip = before.rip := by
        unfold RLPBytes.X86_64.observe
        split <;> try rfl
        split <;> rfl
      exact eventPc ▸ inside (RLPBytes.X86_64.observe i before) (by simp)
    have next := ih (fun ev h => inside ev (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, ← observe_child before i member]
    exact .next live (fun eq => entry.returnSeparate.2 (eq ▸ pc))
      ((callee_fetch entry pc).trans fetched) (retired.symm ▸ next)

theorem checked_call {auth : Authority} {initial s : Cpu} (callee : RLPBytes.X86_64.EqualStatement)
    (entry : Entry auth initial) (cursor : Cursor initial 11 s) (raw : Arguments initial s)
    (args : ChildArgs initial s) :
    ∃ t trace, RLPBytes.X86_64.Completed (childState initial s) t trace ∧
      Replay initial.rip (continuation initial) s ([callEvent initial] ++ trace.map adapt) t ∧
      Cursor initial 12 t ∧ t.regs.rsp = spillAddress initial 7 ∧
      t.regs.rax = endPointer (destination initial) (identifier initial) ∧
      t.mem = RLPBytes.X86_64.writeBytes (childState initial s).mem (destination initial) (encoded initial) ∧
      trace.length ≤ 76 + (length initial).toNat := by
  let child := childState initial s
  have entered := child_entry entry cursor raw args
  obtain ⟨t, trace, completed, bound, _⟩ := callee.termination auth child entered
  obtain ⟨rip, rsp, live, kept⟩ := callee.abi auth child t trace entered completed
  obtain ⟨bytes, encodedBytes, written, result⟩ := callee.reference auth child t trace entered completed
  have fits : (RLPBytes.X86_64.dataBytes child).length < 2^64 := by
    rw [RLPBytes.X86_64.data_length child]
    exact (RLPBytes.X86_64.length child).isLt
  have bytesEq : bytes = RLPBytes.X86_64.result child :=
    Except.ok.inj (encodedBytes.symm.trans (Discv5.RLPBytes.ethlib_equivalent _ fits))
  subst bytes
  obtain ⟨granted, _⟩ := callee.memorySafety auth child t trace entered completed
  have inside : ∀ ev ∈ trace, (calleeCode initial).Contains ev.ip := by
    intro ev member
    obtain ⟨width, execute, _⟩ := granted ev member
    have hit := (execute 0 width).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  have run := (branch entry cursor raw).append (inline_rlp entry completed.1 inside)
  have finalMem : t.mem = RLPBytes.X86_64.writeBytes child.mem (destination initial) (encoded initial) := by
    rw [written, child_output args, args.encoded]
    rfl
  have finalPC : t.rip = sitePC initial.rip 12 := rip.trans (entered_link raw)
  have out : t.regs.rax = endPointer (destination initial) (identifier initial) := by
    rw [result, child_output args, args.encoded]
    rfl
  have encFrame := args.frame.encode entry
  have framed : StackFrame initial t.mem := finalMem.symm ▸ encFrame
  have env := congrArg ambient kept.symm
  have prev : ambient child = ambient initial := cursor.stable
  have stable : ambient t = ambient initial := env.trans prev
  rw [args.len] at bound
  exact ⟨t, trace, completed, run, ⟨finalPC, live, framed, stable⟩, rsp.trans (child_rsp_back raw), out, finalMem, bound⟩

end Discv5.ReqidOut.X86_64
