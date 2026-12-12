import ImportedProofs.Discv5ChallengeNew.X86_64.Lookup
import ImportedProofs.Discv5ChallengeNew.X86_64.HeaderReplay
import ImportedProofs.Discv5ChallengeNew.X86_64.ClockReplay
import ImportedProofs.Discv5ChallengeNew.X86_64.PrologueReplay

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

structure KeptWork (s t : Cpu) : Prop where
  stack : t.regs.rsp = s.regs.rsp - 56#64
  scratchReg : t.regs.r15 = scratch s
  slot : t.regs.rbx = challenge s
  root : t.regs.r12 = root s
  packet : t.regs.r13 = scratch s + 136#64

private theorem KeptWork.transfer {s v t : Cpu} (work : KeptWork s v)
    (stack : t.regs.rsp = s.regs.rsp - 56#64)
    (r15 : t.regs.r15 = v.regs.r15) (rbx : t.regs.rbx = v.regs.rbx)
    (r12 : t.regs.r12 = v.regs.r12) (r13 : t.regs.r13 = v.regs.r13) : KeptWork s t :=
  ⟨stack, r15.trans work.scratchReg, rbx.trans work.slot, r12.trans work.root, r13.trans work.packet⟩

theorem first_work {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    KeptWork s (executeLinear prologue s) := by
  obtain ⟨_, placement⟩ := prologue_replay entry
  obtain ⟨_, _, _, sp, mem, r15, bx, r12, r13, _⟩ := prologue_state s entry.live
  refine ⟨sp, r15, bx, ?_, r13⟩
  change (executeLinear prologue s).regs.get .r12 = root s
  rw [r12, ← mem]
  exact placement.frame.rootWord entry

theorem copy_keeps_work {s v t : Cpu} {site : CopySite}
    (work : KeptWork s v) (stack : t.regs.rsp = s.regs.rsp - 56#64)
    (kept : Copy.X86_64.kept t = Copy.X86_64.kept (enterChild v (Child.copy site |>.code s).base)) :
    KeptWork s t :=
  by
  have r15 := congrArg (fun c : Cpu => c.regs.r15) kept
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) kept
  have r12 := congrArg (fun c : Cpu => c.regs.r12) kept
  have r13 := congrArg (fun c : Cpu => c.regs.r13) kept
  exact work.transfer stack r15 rbx r12 r13

theorem endpoint_arguments {s v : Cpu} (live : v.ms = none) (work : KeptWork s v) :
    let t := executeLinear (endpointBlock.map Plain.instruction) v
    KeptWork s t ∧ (Child.copy .endpoint).Arguments s t := by
  refine ⟨work.transfer ?_ ?_ ?_ ?_ ?_, ?_⟩
  all_goals simp [Child.Arguments, endpointBlock, Plain.instruction, executeLinear, step_pointer,
    step_literal, live, Regs.get, Regs.set, Value.trunc, Size.mask, CopySite.source, CopySite.destination,
    CopySite.offset, endpointBytes, endpointAddress, part, writtenSlot,
    work.stack, work.scratchReg, work.slot, work.root, work.packet]

theorem draw_arguments_with_work {s v : Cpu} (live : v.ms = none) (work : KeptWork s v) :
    let t := executeLinear prepareDraw v
    KeptWork s t ∧ (Child.draw .iv).Arguments s t := by
  obtain ⟨_, _, _, sp, bx, r12, r13, r15, _, rdi, rsi, rdx⟩ := draw_arguments v live
  refine ⟨work.transfer (sp.trans work.stack) r15 bx r12 r13, ?_⟩
  exact ⟨rdi.trans work.root, rsi.trans (by change v.regs.rbx + 72#64 = _; rw [work.slot]; rfl), congrArg BitVec.toNat rdx⟩

theorem protocol_arguments {s v : Cpu} (live : v.ms = none) (work : KeptWork s v)
    (location : v.rip = s.rip + 94#64) :
    let t := executeLinear protocolCopy v
    KeptWork s t ∧ (Child.copy .protocol).Arguments s t := by
  refine ⟨work.transfer ?_ ?_ ?_ ?_ ?_, ?_⟩
  all_goals simp [Child.Arguments, protocolCopy, executeLinear, step_pointer,
    step_protocolSource, step_literal, live, Regs.get, Regs.set, Value.trunc,
    Size.mask, CopySite.source, CopySite.destination, CopySite.offset, protocolBytes,
    protocolAddress, part, writtenSlot, work.stack, work.scratchReg, work.slot, work.root,
    work.packet, location]
  bv_omega

theorem nonce_arguments {s v : Cpu} (live : v.ms = none) (work : KeptWork s v)
    (address : v.regs.rax = challenge s + 94#64) :
    let t := executeLinear nonceCopy v
    KeptWork s t ∧ (Child.copy .nonce).Arguments s t := by
  refine ⟨work.transfer ?_ ?_ ?_ ?_ ?_, ?_⟩
  all_goals simp [Child.Arguments, nonceCopy, executeLinear, step_saveByte, step_pointer,
    step_literal, live, Regs.get, Regs.set, Value.trunc, Size.mask, CopySite.source,
    CopySite.destination, CopySite.offset, nonceBytes, nonceAddress, part, writtenSlot,
    work.stack, work.scratchReg, work.slot, work.root, work.packet, address, BitVec.add_assoc]

theorem idNonce_arguments {s v : Cpu} (live : v.ms = none) (work : KeptWork s v)
    (address : v.regs.rax = challenge s + 109#64) :
    let t := executeLinear secondDraw v
    KeptWork s t ∧ (Child.draw .idNonce).Arguments s t ∧ t.regs.rbp = challenge s + 111#64 := by
  refine ⟨work.transfer ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  all_goals simp [Child.Arguments, secondDraw, executeLinear, step_saveByte, step_pointer,
    step_move, step_literal, live, Regs.get, Regs.set, Value.trunc, Size.mask, DrawSite.destination,
    DrawSite.offset, part, writtenSlot, work.stack, work.scratchReg, work.slot, work.root,
    work.packet, address, BitVec.add_assoc]

theorem find_arguments {s v : Cpu} (live : v.ms = none) (work : KeptWork s v) :
    let t := executeLinear (findBlock.map Plain.instruction) v
    KeptWork s t ∧ (Child.find).Arguments s t ∧ t.regs.rbp = v.regs.rbp := by
  refine ⟨work.transfer ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  all_goals simp [Child.Arguments, findBlock, Plain.instruction, executeLinear, step_move,
    step_pointer, live, Regs.get, Regs.set, senderAddress, work.stack, work.scratchReg,
    work.slot, work.root, work.packet, BitVec.add_assoc]

theorem random_keeps_work {s v t : Cpu} {site : DrawSite}
    (work : KeptWork s v) (stack : t.regs.rsp = s.regs.rsp - 56#64)
    (abi : Random.X86_64.ABI (enterChild v (Child.draw site |>.code s).base) t) :
    KeptWork s t ∧ t.regs.rbp = v.regs.rbp := by
  have regs := abi.2.2.2
  exact ⟨work.transfer stack (regs ⟨5, by decide⟩) (regs ⟨0, by decide⟩)
    (regs ⟨2, by decide⟩) (regs ⟨3, by decide⟩), regs ⟨1, by decide⟩⟩

theorem lookup_stack_and_bp {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 183) :
    let t := lookupSequence v
    t.regs.rsp = v.regs.rsp ∧ t.regs.rbp = v.regs.rbp := by
  have member : wrapperCode s ∈ codeRegions s sha := by simp [codeRegions, wrapperCode]
  have land := Crypto.ARM64.Imported.caller_region_contains_offset _ (entry.codeValid _ member)
    192 (by decide : 192 < extent)
  have canonical := entry.canonicalBytes _ (.inl (shared_code member land))
  have target : X86.canonical (v.rip + 9#64) = true := by
    rw [phase.pc, BitVec.add_assoc]
    exact canonical
  have run := lookup_arguments v phase.live target
  exact ⟨run.2.2.2.1, run.2.2.2.2.1⟩

theorem sequence_arguments {s v : Cpu} (live : v.ms = none)
    (bp : v.regs.rbp = challenge s + 111#64) :
    let t := executeLinear (sequenceBlock.map Plain.instruction) v
    (Child.store).Arguments s t ∧ t.regs.rsp = v.regs.rsp ∧ t.regs.rsi = v.regs.rax := by
  simp [Child.Arguments, sequenceBlock, Plain.instruction, executeLinear, step_move,
    step_pointer, step_literal, live, Regs.get, Regs.set, Value.trunc, Size.mask,
    sequenceBytes, part, writtenSlot, bp, BitVec.add_assoc]

end Discv5.ChallengeNew.X86_64
