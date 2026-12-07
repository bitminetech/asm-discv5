import Proofs.Discv5MsgFinishX86_64Header

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

def payloadStart (s : Cpu) : Address := headerAddress s + BitVec.ofNat 64 (header (length s)).length

theorem payload_offset (s : Cpu) :
    payloadStart s = destination s + BitVec.ofNat 64 (25 + (header (length s)).length) := by
  unfold payloadStart headerAddress
  change destination s + BitVec.ofNat 64 25 + BitVec.ofNat 64 _ = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem payload_fit (s : Cpu) :
    25 + (header (length s)).length + (length s).toNat ≤ (output s).size := by
  change 25 + (header (length s)).length + (length s).toNat ≤ 24 + 1 +
    (header (length s)).length + (length s).toNat
  omega

structure CopyArgs (initial s : Cpu) : Prop where
  cursor : Cursor initial 24 s
  sp : s.regs.rsp = spillAddress initial 7
  dst : s.regs.rdi = payloadStart initial
  src : s.regs.rsi = source initial
  len : s.regs.rdx = length initial
  messageReg : s.regs.r12 = destination initial
  memory : s.mem = afterHeaderMemory initial

theorem prepare_copy {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (before : AfterHeader initial s) :
    ∃ t, Replay initial.rip (continuation initial) s [event initial.rip 21, event initial.rip 22,
      event initial.rip 23] t ∧ CopyArgs initial t := by
  obtain ⟨h21,c22⟩ := before.cursor.moveAt (j := 22) entry .rdi .rax 3 rfl rfl
  obtain ⟨h22,c23⟩ := c22.leaAt (j := 23) entry .rsi .r15 11016 7 rfl rfl
  obtain ⟨h23,c24⟩ := c23.moveAt (j := 24) entry .rdx .rbp 3 rfl rfl
  exact ⟨_, h21.append (h22.append h23), c24, before.sp, before.dst,
    congrArg (· + 11016#64) before.scratchReg, before.lengthReg, before.messageReg, before.memory⟩

def copyInput (initial s : Cpu) : Cpu :=
  enterChild s (copyTarget initial.rip) (sitePC initial.rip 25)

private theorem copy_branch {a : Authority} {initial s : Cpu} (entry : Entry a initial) (args : CopyArgs initial s) :
    Replay initial.rip (continuation initial) s [callEvent initial 24] (copyInput initial s) := by
  apply direct_call (j := 25) entry args.cursor args.sp _ (-9243#64) rfl (exact_copy_target initial.rip)
    (site_add _ 24 25 5#64 rfl)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using entry.copyCanonical 0 (by decide)

def copyGrants (a : Authority) : Copy.X86_64.Grants := ⟨a.executable, a.readable, a.writable⟩

private theorem copy_entry {a : Authority} {initial s : Cpu} (entry : Entry a initial) (args : CopyArgs initial s) :
    Copy.X86_64.Entry (copyGrants a) (copyInput initial s) := by
  let child := copyInput initial s
  have frame : StackFrame initial child.mem := child_frame entry args.cursor.frame args.sp
  have linked : Copy.X86_64.continuation child = sitePC initial.rip 25 := child_link args.sp
  have returns : ¬(copyCode initial).Contains (sitePC initial.rip 25) := by
    intro hit
    have high := hit.2
    change (sitePC initial.rip 25).toNat < (copyTarget initial.rip).toNat + 9 at high
    rw [copy_target_nat entry] at high
    have lo : initial.rip.toNat ≤ (sitePC initial.rip 25).toNat := (site_inside entry 25).1
    have lower := entry.calleeBelow
    omega
  have src : Copy.X86_64.source child = input initial := by
    change Region.mk s.regs.rsi s.regs.rdx.toNat = _
    rw [args.src, args.len]
    rfl
  have dst : Copy.X86_64.destination child =
      ⟨destination initial + BitVec.ofNat 64 (25 + (header (length initial)).length), (length initial).toNat⟩ := by
    change Region.mk s.regs.rdi s.regs.rdx.toNat = _
    rw [args.dst, args.len, payload_offset]
  have stack : Copy.X86_64.stack child = ⟨spillAddress initial 8, 8⟩ := by
    unfold Copy.X86_64.stack
    have childSP : child.regs.rsp = spillAddress initial 8 := child_stack args.sp
    rw [childSP]
  refine {
    loaded := frame.outside.copy entry
    live := args.cursor.live
    dfClear := (congrArg (fun x : Cpu => x.flags.df) args.cursor.stable).trans entry.directionClear
    codeValid := copy_code_valid entry
    sourceValid := src.symm ▸ input_valid entry
    destinationValid := dst.symm ▸ output_slice entry _ _ (payload_fit initial)
    stackValid := stack.symm ▸ child_stack_valid entry
    separate := ?_, separateCode := ?_, separateStack := ?_
    stackAligned := (child_stack args.sp).symm ▸ child_stack_aligned entry
    canonicalReturn := linked.symm ▸ site_canonical entry 25
    externalReturn := linked.symm ▸ returns
    returnExecutable := linked.symm ▸ entry.codeExecutable (callerCode initial) (by simp [code]) _ (site_inside entry 25)
    codeGrant := entry.codeExecutable (copyCode initial) (by simp [code])
    sourceGrant := src.symm ▸ entry.inputReadable
    stackGrant := stack.symm ▸ (fun p h => entry.stackReadable p (nested_inside h))
    destinationGrant := ?_ }
  · rw [src, dst]
    exact fun p x y => input_output entry p x (output_slice_sub entry _ _ (payload_fit initial) y)
  · rw [dst]
    exact fun p x y => entry.outputSeparate (copyCode initial) (by simp [code]) p x
      (output_slice_sub entry _ _ (payload_fit initial) y)
  · rw [stack, dst]
    exact fun p x y => entry.stackSeparate (output initial) (by simp) p
      (output_slice_sub entry _ _ (payload_fit initial) y) (nested_inside x)
  · rw [dst]
    exact fun p x => entry.outputWritable p (output_slice_sub entry _ _ (payload_fit initial) x)

def adaptCopy (e : Copy.X86_64.Observation) : Access :=
  ⟨e.fetch, e.width, e.read, e.write.map (fun a => (a, 1))⟩

private theorem observe_copy (s : Cpu) (i : Instr) (legal : i ∈ Copy.X86_64.instructions) :
    observe s i = adaptCopy (Copy.X86_64.observe s i) := by
  simp only [Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at legal
  rcases legal with rfl | rfl | rfl | rfl
  · rfl
  · by_cases zero : s.regs.rcx = 0#64 <;> simp [observe, Copy.X86_64.copyBytes, Copy.X86_64.observe, adaptCopy, zero]
  · rfl
  · rfl

private theorem copy_fetch_member {u : Cpu} {base : Address} {i : Instr}
    (fetched : Copy.X86_64.fetch base u = some i) : i ∈ Copy.X86_64.instructions := by
  unfold Copy.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · unfold Copy.X86_64.decode at fetched
    split at fetched <;> simp_all [Copy.X86_64.instructions]
  · contradiction

private theorem copy_pc_width {u : Cpu} {base : Address} {i : Instr}
    (fetched : Copy.X86_64.fetch base u = some i) : 0 < i.len := by
  have member := copy_fetch_member fetched
  simp only [Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide

private theorem inline_copy {a : Authority} {initial s t : Cpu} {link : Address}
    (entry : Entry a initial) {trace : List Copy.X86_64.Observation}
    (run : Copy.X86_64.Retires (copyTarget initial.rip) link s trace t)
    (region : ∀ e ∈ trace, 0 < e.width → (copyCode initial).Contains e.fetch) :
    Replay initial.rip (continuation initial) s (trace.map adaptCopy) t := by
  induction run with
  | done => exact .done _
  | @next u last i tail live _ fetched rest ih =>
    have member := copy_fetch_member fetched
    have fields : (Copy.X86_64.observe u i).fetch = u.rip ∧ (Copy.X86_64.observe u i).width = i.len := by
      unfold Copy.X86_64.observe
      split <;> try exact ⟨rfl, rfl⟩
      split <;> exact ⟨rfl, rfl⟩
    have positive : 0 < (Copy.X86_64.observe u i).width := fields.2.symm ▸ copy_pc_width fetched
    have here : (copyCode initial).Contains u.rip := fields.1 ▸ region _ List.mem_cons_self positive
    simp only [List.map_cons, ← observe_copy _ _ member]
    exact .next live (fun eq => entry.returnSeparate _ (by simp [code]) (eq ▸ here))
      ((copy_fetch entry here).trans fetched) (ih (fun e h => region e (List.mem_cons_of_mem _ h)))

def copyTrace (s : Cpu) : List Access :=
  (Copy.X86_64.callTrace (copyTarget s.rip) (payloadStart s) (source s)
    (spillAddress s 8) (length s).toNat).map adaptCopy

def afterCopyMemory (s : Cpu) : Mem :=
  Copy.X86_64.writeBytes ((afterHeaderMemory s).writeSize .q (spillAddress s 8) (sitePC s.rip 25))
    (payloadStart s) (payload s)

structure AfterCopy (initial t : Cpu) : Prop where
  cursor : Cursor initial 25 t
  sp : t.regs.rsp = spillAddress initial 7
  dst : t.regs.rax = payloadStart initial + length initial
  messageReg : t.regs.r12 = destination initial
  memory : t.mem = afterCopyMemory initial

theorem call_copy {a : Authority} {initial s : Cpu} (callee : CheckedCopy)
    (entry : Entry a initial) (args : CopyArgs initial s) :
    ∃ t, Copy.X86_64.Entry (copyGrants a) (copyInput initial s) ∧
      Copy.X86_64.Completed (copyInput initial s) t
        (Copy.X86_64.callTrace (copyTarget initial.rip) (payloadStart initial) (source initial)
          (spillAddress initial 8) (length initial).toNat) ∧
      Replay initial.rip (continuation initial) s (callEvent initial 24 :: copyTrace initial) t ∧
      AfterCopy initial t := by
  let child := copyInput initial s
  have allowed := copy_entry entry args
  have native := Copy.X86_64.replay child allowed.live allowed.dfClear allowed.loaded allowed.canonicalReturn
    (by
      intro off seen eq
      have valid : off < 9 := by
        simp only [Copy.X86_64.offsets, List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with rfl | rfl | rfl | rfl <;> decide
      have atCode := offset_in allowed.codeValid valid
      apply allowed.externalReturn
      change (Copy.X86_64.code child).Contains (child.mem.readSize .q child.regs.rsp)
      rw [eq]
      exact atCode)
    (fun i hi j hj eq => allowed.separateCode _ (offset_in allowed.codeValid hj)
      (eq ▸ offset_in allowed.destinationValid hi))
    (fun i hi j hj eq => allowed.separateStack _ (offset_in allowed.stackValid hj)
      (eq ▸ offset_in allowed.destinationValid hi))
    (fun i hi j hj eq => allowed.separate _ (offset_in allowed.sourceValid hj)
      (eq ▸ offset_in allowed.destinationValid hi))
  let t := Copy.X86_64.afterCall child
  let trace := Copy.X86_64.callTrace child.rip child.regs.rdi child.regs.rsi child.regs.rsp child.regs.rdx.toNat
  have done : Copy.X86_64.Completed child t trace := ⟨native, rfl⟩
  have safety := (callee.memorySafety (copyGrants a) child t trace allowed done).1
  have ABI := callee.abi (copyGrants a) child t trace allowed done
  have out := (callee.reference (copyGrants a) child t trace allowed done).2
  have inside (e : Copy.X86_64.Observation) (seen : e ∈ trace) (pos : 0 < e.width) :
      (copyCode initial).Contains e.fetch := by
    have point := ((safety e seen).1 0 pos).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using point
  have path := (copy_branch entry args).append (inline_copy entry native inside)
  have regs : child.regs.rdi = payloadStart initial ∧ child.regs.rsi = source initial ∧
      child.regs.rdx = length initial := ⟨args.dst, args.src, args.len⟩
  have childSP : child.regs.rsp = spillAddress initial 8 := child_stack args.sp
  have childMem : child.mem = s.mem.writeSize .q (spillAddress initial 8) (sitePC initial.rip 25) := child_memory args.sp
  change Replay initial.rip (continuation initial) s ([callEvent initial 24] ++ trace.map adaptCopy) t at path
  have exactTrace : trace = Copy.X86_64.callTrace (copyTarget initial.rip) (payloadStart initial)
      (source initial) (spillAddress initial 8) (length initial).toNat := by
    unfold trace
    rw [regs.1, regs.2.1, regs.2.2, childSP]
    rfl
  rw [exactTrace] at path done
  have frame : StackFrame initial child.mem := child_frame entry args.cursor.frame args.sp
  have original := payload_same entry frame.outside
  have memory : t.mem = afterCopyMemory initial := by
    change Copy.X86_64.writeBytes child.mem child.regs.rdi
      (Copy.X86_64.readBytes child.mem child.regs.rsi child.regs.rdx.toNat) = _
    rw [regs.1, regs.2.1, regs.2.2, original, childMem, args.memory]
    rfl
  have keepsStack : StackFrame initial t.mem := by
    change StackFrame initial (Copy.X86_64.writeBytes child.mem child.regs.rdi
      (Copy.X86_64.readBytes child.mem child.regs.rsi child.regs.rdx.toNat))
    rw [regs.1, regs.2.1, regs.2.2, original, payload_offset]
    exact frame.writeBytes entry _ _ (by
      unfold payload
      rw [Copy.X86_64.readBytes_length]
      exact payload_fit initial)
  have stable : ambient t = ambient initial := by
    have same : ambient (Copy.X86_64.kept t) = ambient (Copy.X86_64.kept child) := congrArg ambient ABI.1
    exact same.trans args.cursor.stable
  have sp : t.regs.rsp = spillAddress initial 7 := by
    have raw : t.regs.rsp = child.regs.rsp + 8#64 := ABI.2.1
    rwa [childSP, child_rsp_back] at raw
  have output : t.regs.rax = payloadStart initial + length initial := by rwa [regs.1, regs.2.2] at out
  have r12 := congrArg (fun state : Cpu => state.regs.r12) ABI.1
  exact ⟨t, allowed, done, path, ⟨⟨ABI.2.2.trans (child_link args.sp), args.cursor.live, keepsStack, stable⟩,
    sp, output, r12.trans args.messageReg, memory⟩⟩

end Discv5.MsgFinish.X86_64
