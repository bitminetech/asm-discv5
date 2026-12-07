import Proofs.Discv5MsgFinishX86_64Calls

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def headerInput (initial s : Cpu) : Cpu :=
  enterChild s (headerTarget initial.rip) (sitePC initial.rip 21)

private theorem header_target {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    canonical (headerTarget initial.rip) = true := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    entry.headerCanonical 0 (by decide)

private theorem header_branch {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : HeaderReady initial s) :
    Replay initial.rip (continuation initial) s [callEvent initial 20] (headerInput initial s) :=
  direct_call (j := 21) entry ready.cursor ready.sp _ (-9017#64) rfl (exact_header_target initial.rip)
    (site_add _ 20 21 5#64 rfl) (header_target entry)

private theorem header_width (s : Cpu) : 25 + (header (length s)).length ≤ (output s).size := by
  change 25 + (header (length s)).length ≤ 24 + 1 + (header (length s)).length + (length s).toNat
  omega

theorem header_out {initial s : Cpu} (ready : HeaderReady initial s) :
    RLPHeader.X86_64.output (headerInput initial s) =
      ⟨headerAddress initial, (header (length initial)).length⟩ := by
  have agreeing : header (length initial) = RLPHeader.reference (length initial) 0xc0#64 :=
    RLPHeader.ethlibReference_eq _ _ (.inr rfl)
  change Region.mk s.regs.rdi (RLPHeader.reference s.regs.rsi s.regs.rdx).length = _
  rw [ready.dst, ready.len, ready.tag, agreeing]

private theorem header_entry {auth : Authority} {initial s : Cpu} (entry : Entry auth initial)
    (ready : HeaderReady initial s) : RLPHeader.X86_64.Entry auth (headerInput initial s) := by
  let child := headerInput initial s
  have frame : StackFrame initial child.mem := child_frame entry ready.cursor.frame ready.sp
  have out := header_out ready
  have memLink : RLPHeader.X86_64.continuation child = sitePC initial.rip 21 := child_link ready.sp
  have childSP : child.regs.rsp = spillAddress initial 8 := child_stack ready.sp
  have nested : RLPHeader.X86_64.returnSlot child = ⟨spillAddress initial 8, 8⟩ := by
    unfold RLPHeader.X86_64.returnSlot
    rw [childSP]
  have finishAddr := site_inside entry 21
  have codeApart : ¬(headerCode initial).Contains (sitePC initial.rip 21) := by
    intro hit
    have h := hit.2
    change (sitePC initial.rip 21).toNat < (headerTarget initial.rip).toNat + 70 at h
    rw [header_target_nat entry] at h
    have lo := entry.calleeBelow
    have k : initial.rip.toNat ≤ (sitePC initial.rip 21).toNat := finishAddr.1
    omega
  refine {
    live := ready.cursor.live
    loaded := frame.outside.header entry
    validTag := .inr ready.tag
    codeExtent := header_code_valid entry
    outputExtent := ?_
    pointerNoWrap := ?_
    stackExtent := ?_
    codeSeparate := ?_
    stackSeparate := ?_
    stackAligned := ?_
    directionClear := ?_
    returnStackCanonical := ?_
    longTarget := entry.headerCanonical 16 (by decide)
    loopTarget := entry.headerCanonical 46 (by decide)
    returnTarget := memLink.symm ▸ site_canonical entry 21
    codeExecutable := entry.codeExecutable (headerCode initial) (by simp [code])
    outputWritable := ?_
    stackReadable := ?_
    returnOutside := memLink.symm ▸ codeApart
    returnExecutable := memLink.symm ▸ entry.codeExecutable (callerCode initial) (by simp [code]) _ finishAddr }
  · rw [out]
    exact output_slice entry _ _ (header_width initial)
  · rw [out]
    change (destination initial + BitVec.ofNat 64 25).toNat + (header (length initial)).length < 2^64
    have cap := header_width initial
    have whole := output_nowrap entry
    change (destination initial).toNat + (output initial).size < 2^64 at whole
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 25 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [nested]
    exact child_stack_valid entry
  · rw [out]
    exact fun p input output => entry.outputSeparate (headerCode initial) (by simp [code]) p input
      (output_slice_sub entry _ _ (header_width initial) output)
  · rw [nested, out]
    exact fun p inputHit outputHit => entry.stackSeparate (output initial) (by simp) p
      (output_slice_sub entry _ _ (header_width initial) outputHit) (nested_inside inputHit)
  · change child.regs.rsp.toNat % 16 = 8
    rw [childSP]
    exact child_stack_aligned entry
  · exact (congrArg (fun x : Cpu => x.flags.df) ready.cursor.stable).trans entry.directionClear
  · change canonical (child.regs.rsp + 8#64) = true
    rw [childSP, child_rsp_back]
    exact entry.nestedStackCanonical
  · rw [out]
    exact fun p inside => entry.outputWritable p (output_slice_sub entry _ _ (header_width initial) inside)
  · rw [nested]
    exact fun p hit => entry.stackReadable p (nested_inside hit)

def adaptHeader (e : RLPHeader.X86_64.Access) : Access :=
  ⟨e.ip, e.width, e.read.map (fun a => (a, 8)), e.write.map (fun w => (w.1, 1))⟩

private theorem observe_header (s : Cpu) (i : Instr) (member : i ∈ RLPHeader.X86_64.instructions) :
    observe s i = adaptHeader (RLPHeader.X86_64.observe i s) := by
  simp only [RLPHeader.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem inline_header {auth : Authority} {initial s t : Cpu} {trace : List RLPHeader.X86_64.Access}
    (entry : Entry auth initial) (run : RLPHeader.X86_64.Retires (headerTarget initial.rip) s trace t)
    (inside : ∀ ev ∈ trace, (headerCode initial).Contains ev.ip) :
    Replay initial.rip (continuation initial) s (trace.map adaptHeader) t := by
  induction run with
  | done => exact .done _
  | @next before after final tail i live fetched member retired _ _ _ ih =>
    have eventPc : (RLPHeader.X86_64.observe i before).ip = before.rip := by
      unfold RLPHeader.X86_64.observe
      split <;> rfl
    have pc : (headerCode initial).Contains before.rip :=
      eventPc ▸ inside (RLPHeader.X86_64.observe i before) List.mem_cons_self
    have next := ih (fun ev h => inside ev (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, ← observe_header before i member]
    exact .next live (fun eq => entry.returnSeparate (headerCode initial) (by simp [code]) (eq ▸ pc))
      ((header_fetch entry pc).trans fetched) (retired.symm ▸ next)

private theorem writeBytes_eq (m : Mem) (p : Address) (bytes : List (BitVec 8)) :
    RLPHeader.X86_64.writeBytes m p bytes = Copy.X86_64.writeBytes m p bytes := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih => exact ih (m.write p b) (p + 1#64)

def afterHeaderMemory (s : Cpu) : Mem :=
  Copy.X86_64.writeBytes ((initialized s).writeSize .q (spillAddress s 8) (sitePC s.rip 21))
    (headerAddress s) (header (length s))

structure AfterHeader (initial s : Cpu) : Prop where
  cursor : Cursor initial 21 s
  sp : s.regs.rsp = spillAddress initial 7
  dst : s.regs.rax = headerAddress initial + BitVec.ofNat 64 (header (length initial)).length
  scratchReg : s.regs.r15 = scratch initial
  messageReg : s.regs.r12 = destination initial
  lengthReg : s.regs.rbp = length initial
  memory : s.mem = afterHeaderMemory initial

theorem call_header {auth : Authority} {initial s : Cpu} (callee : CheckedHeader)
    (entry : Entry auth initial) (ready : HeaderReady initial s) :
    ∃ t trace, RLPHeader.X86_64.Entry auth (headerInput initial s) ∧
      RLPHeader.X86_64.Completed (headerInput initial s) t trace ∧
      Replay initial.rip (continuation initial) s (callEvent initial 20 :: trace.map adaptHeader) t ∧
      AfterHeader initial t ∧ trace.length ≤ 67 := by
  let child := headerInput initial s
  have allowed := header_entry entry ready
  obtain ⟨t, trace, done, count, _⟩ := callee.termination auth child allowed
  have security := (callee.memorySafety auth child t trace allowed done).1
  have inside (e : RLPHeader.X86_64.Access) (seen : e ∈ trace) : (headerCode initial).Contains e.ip := by
    obtain ⟨positive, atPc, _⟩ := security e seen
    have hit := (atPc 0 positive).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  have native := (header_branch entry ready).append (inline_header entry done.1 inside)
  have abi := callee.abi auth child t trace allowed done
  have value := callee.reference auth child t trace allowed done
  dsimp only at value
  have len : child.regs.rsi = length initial := ready.len
  have tag : child.regs.rdx = 192#64 := ready.tag
  rw [header_out ready, len, tag, writeBytes_eq] at value
  have saved : StackFrame initial t.mem := by
    rw [value.1]
    exact (child_frame entry ready.cursor.frame ready.sp).writeBytes entry 25 (header (length initial))
      (header_width initial)
  have liveFrame : ambient t = ambient initial := by
    have same : ambient (RLPHeader.X86_64.protectedState t) =
        ambient (RLPHeader.X86_64.protectedState child) := congrArg ambient abi.2.2.2.symm
    exact same.trans ready.cursor.stable
  have memory : t.mem = afterHeaderMemory initial := by
    have childMem : child.mem = s.mem.writeSize .q (spillAddress initial 8) (sitePC initial.rip 21) :=
      child_memory ready.sp
    rw [value.1, childMem, ready.memory]
    rfl
  have r15 := congrArg (fun x : Cpu => x.regs.r15) abi.2.2.2.symm
  have r12 := congrArg (fun x : Cpu => x.regs.r12) abi.2.2.2.symm
  have rbp := congrArg (fun x : Cpu => x.regs.rbp) abi.2.2.2.symm
  have sp := abi.2.1
  have childSP : child.regs.rsp = spillAddress initial 8 := child_stack ready.sp
  rw [childSP, child_rsp_back] at sp
  exact ⟨t, trace, allowed, done, native, ⟨⟨abi.1.trans (child_link ready.sp), abi.2.2.1, saved, liveFrame⟩,
    sp, value.2, r15.trans ready.scratchReg, r12.trans ready.messageReg, rbp.trans ready.lengthReg, memory⟩, count⟩

end Discv5.MsgFinish.X86_64
