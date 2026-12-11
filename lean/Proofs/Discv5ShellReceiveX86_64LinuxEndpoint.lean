import Proofs.Discv5ShellReceiveX86_64LinuxAccess
import Equal.Discv5ShellEndpointX86_64Linux

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.ShellEndpoint.X86_64 (Completed)

set_option maxRecDepth 4096

def endpointGrants (g : Discv5.ShellNow.X86_64.Linux.Grants) : Discv5.Zero.X86_64.Grants :=
  ⟨g.executable, g.readable, g.writable⟩

private theorem shifted_output {s : Cpu} (whole : (eventRegion s).Valid) :
    let r : Region := ⟨s.regs.rdx + 16, 32⟩
    r.Valid ∧ ∀ p, r.Contains p → (eventRegion s).Contains p := by
  change (s.regs.rdx + 16#64).toNat + 32 ≤ 2^64 ∧
    ∀ p : Val, (s.regs.rdx + 16#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rdx + 16#64).toNat + 32 →
      s.regs.rdx.toNat ≤ p.toNat ∧ p.toNat < s.regs.rdx.toNat + eventCapacity
  change s.regs.rdx.toNat + 1336 ≤ 2^64 at whole
  have start : (s.regs.rdx + 16#64).toNat = s.regs.rdx.toNat + 16 := by
    rw [BitVec.toNat_add]
    change (s.regs.rdx.toNat + 16) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [start]
  unfold eventCapacity
  constructor
  · omega
  · intro a inside
    omega

private theorem endpoint_outside_caller {g table socket deadline s a}
    (e : Entry g table socket deadline s) (inCaller : (text s.rip).Contains a) :
    ¬ (endpointText s.rip).Contains a := by
  intro wrongly
  change s.rip.toNat ≤ a.toNat ∧ _ at inCaller
  change (s.rip - 800#64).toNat ≤ a.toNat ∧
    a.toNat < (s.rip - 800#64).toNat + (Discv5.ShellEndpoint.X86_64.image .linux).length at wrongly
  rw [BitVec.toNat_sub_of_le e.codeRoom] at wrongly
  have bound : (Discv5.ShellEndpoint.X86_64.image .linux).length ≤ 800 := by decide
  change s.rip.toNat - 800 ≤ a.toNat ∧
    a.toNat < s.rip.toNat - 800 + (Discv5.ShellEndpoint.X86_64.image .linux).length at wrongly
  have := e.codeRoom
  omega

theorem endpoint_entry {g table socket deadline s child}
    (e : Entry g table socket deadline s) (stable : Frame s child) (live : child.ms = none)
    (pc : child.rip = endpointBase s.rip)
    (sp : child.regs.rsp = s.regs.rsp - 224)
    (source : child.regs.rdi = s.regs.rsp - 216)
    (destination : child.regs.rsi = s.regs.rdx + 16)
    (link : Discv5.ShellEndpoint.X86_64.continuation child = endpointResume s.rip) :
    Discv5.ShellEndpoint.X86_64.Entry .linux (endpointGrants g) child := by
  have whole := e.regionsValid (eventRegion s) (by simp)
  obtain ⟨outputValid, outputIncluded⟩ := shifted_output whole
  have srcNat : child.regs.rdi.toNat = s.regs.rsp.toNat - 216 := by
    rw [source, BitVec.toNat_sub_of_le]
    · rfl
    · have := e.stackRoom
      change 216 ≤ s.regs.rsp.toNat
      omega
  have spNat : child.regs.rsp.toNat = s.regs.rsp.toNat - 224 := by
    rw [sp, BitVec.toNat_sub_of_le]
    · rfl
    · have := e.stackRoom
      change 224 ≤ s.regs.rsp.toNat
      omega
  have frameNat : (frame s.regs.rsp).base.toNat = s.regs.rsp.toNat - 248 :=
    BitVec.toNat_sub_of_le e.stackRoom
  have sourceIncluded (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.inputRegion child).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rdi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rdi.toNat + 24 at inside
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 248
    rw [srcNat] at inside
    rw [frameNat]
    have := e.stackRoom
    omega
  have slotIncluded (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.returnSlot child).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at inside
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 248
    rw [spNat] at inside
    rw [frameNat]
    have := e.stackRoom
    omega
  have outIn (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.outputRegion child).Contains a) :
      (eventRegion s).Contains a := by
    apply outputIncluded a
    change child.regs.rsi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsi.toNat + 32 at inside
    rw [destination] at inside
    exact inside
  have callerReturn : (text s.rip).Contains (Discv5.ShellEndpoint.X86_64.continuation child) := by
    rw [link]
    exact offset_in e.codeValid (by change 262 < image.length; decide)
  refine ⟨?_, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Discv5.ShellEndpoint.X86_64.ImageLoaded Discv5.ShellEndpoint.X86_64.memoryImage
    rw [pc]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    · intro i hi fit
      simp only [List.getElem_map, List.getElem_range]
      rw [stable, e.endpointLoaded i fit, getElem!_pos (Discv5.ShellEndpoint.X86_64.image .linux) i fit]
      exact e.codeApart _ (.inr (.inr (offset_in e.endpointCodeValid fit)))
  · rw [Discv5.ShellEndpoint.X86_64.code, pc]
    exact e.endpointCodeValid
  · change child.regs.rdi.toNat + 24 ≤ 2^64
    rw [srcNat]
    have := s.regs.rsp.isLt
    omega
  · change child.regs.rsi.toNat + 32 ≤ 2^64
    rw [destination]
    exact outputValid
  · change child.regs.rsp.toNat + 8 ≤ 2^64
    rw [spNat]
    have := s.regs.rsp.isLt
    omega
  · rw [spNat]
    have := e.stackRoom
    have := e.stackAligned
    omega
  · apply (e.readGrant _ (.inl ?_)).2
    rw [sp]
    simpa using stack_span e (width := 224) (off := 8) (i := 0) (by decide) (by decide)
  · intro a code
    rw [Discv5.ShellEndpoint.X86_64.code, pc] at code
    exact e.codeGrant a (.inr (.inr code))
  · intro a read
    exact e.readGrant a (.inl (read.elim (sourceIncluded a) (slotIncluded a)))
  · intro a write
    exact e.writeGrant a (.inr (outIn a write))
  · intro a code write
    rw [Discv5.ShellEndpoint.X86_64.code, pc] at code
    exact e.codeApart a (.inr (.inr code)) (.inr (outIn a write))
  · intro a read write
    exact e.outputApart a (sourceIncluded a read) (outIn a write)
  · intro a read write
    exact e.outputApart a (slotIncluded a read) (outIn a write)
  · intro inside
    rw [Discv5.ShellEndpoint.X86_64.code, pc] at inside
    exact endpoint_outside_caller e callerReturn inside
  · exact (e.codeGrant _ (.inl callerReturn)).2
  · exact (e.codeGrant _ (.inl callerReturn)).1

theorem checked_endpoint_result {g table socket deadline s child after trace}
    (e : Entry g table socket deadline s) (stable : Frame s child) (live : child.ms = none)
    (pc : child.rip = endpointBase s.rip)
    (sp : child.regs.rsp = s.regs.rsp - 224)
    (source : child.regs.rdi = s.regs.rsp - 216)
    (destination : child.regs.rsi = s.regs.rdx + 16)
    (link : Discv5.ShellEndpoint.X86_64.continuation child = endpointResume s.rip)
    (run : Completed .linux (endpointBase s.rip) (endpointResume s.rip) child trace after) :
    Discv5.ShellEndpoint.X86_64.Result .linux child after := by
  have childEntry := endpoint_entry e stable live pc sp source destination link
  have executed : Completed .linux child.rip (Discv5.ShellEndpoint.X86_64.continuation child) child trace after := by
    rw [pc, link]
    exact run
  exact X86_64.Linux.discv5_shell_endpoint.equal.reference _ _ _ _ childEntry executed

def savePacketLength : Instr := ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩
def prepareSenderAddress : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
def prepareEventEndpoint : Instr := ⟨.lea .q .rsi {base := some .r12, disp := 16}, 5⟩
def endpointCallInstruction : Instr := ⟨.call (.rel (-1062)), 5⟩

def lengthSaved (u : Cpu) : Cpu := step savePacketLength u
def sourcePrepared (u : Cpu) : Cpu := step prepareSenderAddress (lengthSaved u)
def destinationPrepared (u : Cpu) : Cpu := step prepareEventEndpoint (sourcePrepared u)
def calledEndpoint (s u : Cpu) : Cpu :=
  ((destinationPrepared u).push .q (endpointResume s.rip)).setRip (endpointBase s.rip)

theorem invoke_endpoint {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨57, by decide⟩) (live : u.ms = none) (stable : Frame s u)
    (sp : u.regs.rsp = s.regs.rsp - 216) (event : u.regs.r12 = s.regs.rdx) :
    let child := calledEndpoint s u
    Replay s.rip (continuation s) s.regs.rsp u
      [.user (observe u savePacketLength), .user (observe (lengthSaved u) prepareSenderAddress),
        .user (observe (sourcePrepared u) prepareEventEndpoint),
        .user (observe (destinationPrepared u) endpointCallInstruction)] [] child ∧
      Discv5.ShellEndpoint.X86_64.Entry .linux (endpointGrants g) child ∧ Frame s child ∧
      child.regs.rsp = s.regs.rsp - 224 ∧ child.regs.r14 = u.regs.rax ∧
      child.regs.rdi = s.regs.rsp - 216 ∧ child.regs.rsi = s.regs.rdx + 16 ∧
      Discv5.ShellEndpoint.X86_64.continuation child = endpointResume s.rip ∧
      child.mem = u.mem.writeSize .q (s.regs.rsp - 224) (endpointResume s.rip) ∧
      child.regs.r12 = u.regs.r12 ∧ child.flags.df = u.flags.df ∧
      TraceWithin s [.user (observe u savePacketLength), .user (observe (lengthSaved u) prepareSenderAddress),
        .user (observe (sourcePrepared u) prepareEventEndpoint),
        .user (observe (destinationPrepared u) endpointCallInstruction)] := by
  have a : lengthSaved u = {u with
      regs := {u.regs with r14 := u.regs.rax}
      rip := pcAt s.rip ⟨58, by decide⟩} := by
    rw [lengthSaved, savePacketLength, step_mov_reg_reg .q .r14 .rax live]
    simp [Regs.get, Regs.set, Cpu.getReg, Value.writeView, pc, pcAt, offsets, BitVec.add_assoc]
  have b : sourcePrepared u = {u with
      regs := {u.regs with r14 := u.regs.rax, rdi := u.regs.rsp}
      rip := pcAt s.rip ⟨59, by decide⟩} := by
    rw [sourcePrepared, prepareSenderAddress, step_mov_reg_reg .q .rdi .rsp (by simpa [a]), a]
    simp [Regs.get, Regs.set, Cpu.getReg, Value.writeView, pcAt, offsets, BitVec.add_assoc]
  have c : destinationPrepared u = {u with
      regs := {u.regs with r14 := u.regs.rax, rdi := u.regs.rsp, rsi := s.regs.rdx + 16}
      rip := pcAt s.rip ⟨60, by decide⟩} := by
    rw [destinationPrepared, prepareEventEndpoint, step_lea .q .rsi _ (by simpa [b]) rfl, b]
    simp [Ea.offset, Regs.get, Regs.set, Value.writeView, pcAt, offsets, event, BitVec.add_assoc]
  have here : (destinationPrepared u).rip + 5#64 + (-1062) = endpointBase s.rip := by
    rw [c]
    simp [pcAt, offsets, endpointBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  have targetIn : (endpointText s.rip).Contains (endpointBase s.rip) := by
    simpa only [BitVec.add_zero] using offset_in e.endpointCodeValid
      (show 0 < (endpointText s.rip).size from by change 0 < (Discv5.ShellEndpoint.X86_64.image .linux).length; decide)
  have canon : canonical ((destinationPrepared u).rip + 5#64 + (-1062)) = true := by
    rw [here]
    exact (e.codeGrant _ (.inr (.inr targetIn))).2
  have called : step endpointCallInstruction (destinationPrepared u) = calledEndpoint s u := by
    rw [endpointCallInstruction, Discv5.Bucket.X86_64.call_effect _ _ (by simpa [c]) canon, here]
    have ret : (destinationPrepared u).rip + 5#64 = endpointResume s.rip := by
      rw [c]
      simp [pcAt, offsets, endpointResume, BitVec.add_assoc]
    rw [ret]
    rfl
  have childRegs :
      (calledEndpoint s u).regs = {u.regs with
        rsp := s.regs.rsp - 224
        r14 := u.regs.rax
        rdi := s.regs.rsp - 216
        rsi := s.regs.rdx + 16} := by
    simp [calledEndpoint, c, Cpu.push, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView,
      sp, BitVec.sub_sub]
  have childStable : Frame s (calledEndpoint s u) := by
    intro addr outside
    simp only [calledEndpoint, c, Cpu.push, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Regs.get]
    unfold Mem.writeSize
    rw [Discv5.Bucket.X86_64.writeN_outside, stable addr outside]
    intro j fit same
    change j < 8 at fit
    have inside := stack_span e (width := 224) (off := 0) (i := j) (by decide) (by omega)
    rw [sp, BitVec.sub_sub] at same
    exact outside (.inl (same ▸ (by simpa only [BitVec.add_zero] using inside)))
  have childLink : Discv5.ShellEndpoint.X86_64.continuation (calledEndpoint s u) = endpointResume s.rip :=
    Discv5.Bucket.X86_64.read_write_word _ _ _
  have childLive : (calledEndpoint s u).ms = none := by
    simp [calledEndpoint, c, Cpu.push, Cpu.setReg, Cpu.setRip, live]
  have childSp : (calledEndpoint s u).regs.rsp = s.regs.rsp - 224 := by rw [childRegs]
  have childSource : (calledEndpoint s u).regs.rdi = s.regs.rsp - 216 := by rw [childRegs]
  have childDest : (calledEndpoint s u).regs.rsi = s.regs.rdx + 16 := by rw [childRegs]
  have childEntry := endpoint_entry e childStable childLive rfl childSp childSource childDest childLink
  have ra : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u savePacketLength)] [] (lengthSaved u) :=
    ordinary_step e ⟨57, by decide⟩ _ rfl live stable pc rfl
  have rb : Replay s.rip (continuation s) s.regs.rsp (lengthSaved u)
      [.user (observe (lengthSaved u) prepareSenderAddress)] [] (sourcePrepared u) :=
    ordinary_step e ⟨58, by decide⟩ _ rfl (by simpa [a]) (by simpa [Frame, a] using stable) (by rw [a]) rfl
  have rc : Replay s.rip (continuation s) s.regs.rsp (sourcePrepared u)
      [.user (observe (sourcePrepared u) prepareEventEndpoint)] [] (destinationPrepared u) :=
    ordinary_step e ⟨59, by decide⟩ _ rfl (by simpa [b]) (by simpa [Frame, b] using stable) (by rw [b]) rfl
  have rd : Replay s.rip (continuation s) s.regs.rsp (destinationPrepared u)
      [.user (observe (destinationPrepared u) endpointCallInstruction)] [] (calledEndpoint s u) :=
    ordinary_step e ⟨60, by decide⟩ _ rfl (by simpa [c]) (by simpa [Frame, c] using stable) (by rw [c]) called
  refine ⟨ra.append (rb.append (rc.append rd)), childEntry, childStable, childSp, (by rw [childRegs]),
    childSource, childDest, childLink, ?_, ?_, ?_, ?_⟩
  · simp [calledEndpoint, c, Cpu.push, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Regs.get, sp, BitVec.sub_sub]
  · rw [childRegs]
  · simp [calledEndpoint, c, Cpu.push, Cpu.setReg, Cpu.setRip, Cpu.writeMem]
  · intro obs listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact ⟨parent_fetch_within (length := 3) e pc (by decide), AccessWithin.noData rfl rfl⟩
    · have site : (lengthSaved u).rip = pcAt s.rip ⟨58, by decide⟩ := by rw [a]
      exact ⟨parent_fetch_within (length := 3) e site (by decide), AccessWithin.noData rfl rfl⟩
    · have site : (sourcePrepared u).rip = pcAt s.rip ⟨59, by decide⟩ := by rw [b]
      exact ⟨parent_fetch_within (length := 5) e site (by decide), AccessWithin.noData rfl rfl⟩
    · have site : (destinationPrepared u).rip = pcAt s.rip ⟨60, by decide⟩ := by rw [c]
      refine ⟨parent_fetch_within (length := 5) e site (by decide), AccessWithin.writeOnly rfl rfl ?_⟩
      intro i fit
      left
      change (frame s.regs.rsp).Contains ((destinationPrepared u).regs.rsp - 8 + BitVec.ofNat 64 i)
      rw [c]
      change (frame s.regs.rsp).Contains (u.regs.rsp - 8 + BitVec.ofNat 64 i)
      rw [sp, BitVec.sub_sub]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        stack_span e (width := 224) (off := 0) (i := i) (by decide) (by omega)

structure EndpointExit (s child after : Cpu) : Prop where
  live : after.ms = none
  resume : after.rip = Discv5.ShellEndpoint.X86_64.continuation child
  rsp : after.regs.rsp = s.regs.rsp - 216
  preserved : ∀ r : GPR, r ∉ [.rax, .rcx, .rdx, .rsp] → after.regs.get r = child.regs.get r
  result : Discv5.ShellEndpoint.X86_64.Result .linux child after
  frame : Frame s after
  outputFrame : Discv5.ShellEndpoint.X86_64.Frame child after.mem
  direction : after.flags.df = child.flags.df
  localFrame : LocalFrame s child.mem after.mem

theorem checked_endpoint_exit {g table socket deadline s child after trace}
    (e : Entry g table socket deadline s)
    (stable : Frame s child) (entry : Discv5.ShellEndpoint.X86_64.Entry .linux (endpointGrants g) child)
    (stack : child.regs.rsp = s.regs.rsp - 224) (output : child.regs.rsi = s.regs.rdx + 16)
    (run : Completed .linux child.rip (Discv5.ShellEndpoint.X86_64.continuation child) child trace after) :
    EndpointExit s child after := by
  obtain ⟨live, resume, sp, preserved⟩ :=
    X86_64.Linux.discv5_shell_endpoint.equal.abi _ _ _ _ entry run
  have ref := X86_64.Linux.discv5_shell_endpoint.equal.reference _ _ _ _ entry run
  obtain ⟨_, mem⟩ := X86_64.Linux.discv5_shell_endpoint.equal.memorySafety _ _ _ _ entry run
  have fx := X86_64.Linux.discv5_shell_endpoint.equal.effects _ _ _ _ entry run
  refine ⟨live, resume, ?_, preserved, ref, ?_, mem, fx.1, ?_⟩
  · rw [sp, stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro a outside
    rw [mem, stable a outside]
    intro written
    apply outside
    right
    have whole := e.regionsValid (eventRegion s) (by simp)
    apply (shifted_output whole).2 a
    change child.regs.rsi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsi.toNat + 32 at written
    rw [output] at written
    exact written

  · intro a outside
    apply mem
    intro written
    apply outside
    right
    have whole := e.regionsValid (eventRegion s) (by simp)
    apply (shifted_output whole).2 a
    change child.regs.rsi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsi.toNat + 32 at written
    rw [output] at written
    exact written

theorem checked_endpoint_trace {g table socket deadline s child after trace}
    (e : Entry g table socket deadline s)
    (entry : Discv5.ShellEndpoint.X86_64.Entry .linux (endpointGrants g) child)
    (pc : child.rip = endpointBase s.rip) (stack : child.regs.rsp = s.regs.rsp - 224)
    (input : child.regs.rdi = s.regs.rsp - 216) (output : child.regs.rsi = s.regs.rdx + 16)
    (run : Completed .linux child.rip (Discv5.ShellEndpoint.X86_64.continuation child) child trace after) :
    TraceWithin s (trace.map .endpoint) := by
  have grants := (X86_64.Linux.discv5_shell_endpoint.equal.memorySafety _ _ _ _ entry run).1
  have frameBase : (frame s.regs.rsp).base.toNat = s.regs.rsp.toNat - 248 :=
    BitVec.toNat_sub_of_le e.stackRoom
  have enough := e.stackRoom
  have source (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.inputRegion child).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rdi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rdi.toNat + 24 at inside
    rw [input, BitVec.toNat_sub_of_le (show 216 ≤ s.regs.rsp.toNat by omega)] at inside
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 248
    rw [frameBase]
    change s.regs.rsp.toNat - 216 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 216 + 24 at inside
    omega
  have returnWord (a : Val) (inside : (Discv5.ShellEndpoint.X86_64.returnSlot child).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at inside
    rw [stack, BitVec.toNat_sub_of_le (show 224 ≤ s.regs.rsp.toNat by omega)] at inside
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 248
    rw [frameBase]
    change s.regs.rsp.toNat - 224 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 224 + 8 at inside
    omega
  intro obs member
  obtain ⟨raw, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨code, reads, writes⟩ := grants raw listed
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro i fit
    right; right
    have inside := (code i fit).1
    rw [Discv5.ShellEndpoint.X86_64.code, pc] at inside
    exact inside
  · intro p n shape i fit
    left
    exact ((reads p n shape i fit).1).elim (source _) (returnWord _)
  · intro p n shape i fit
    right
    have inside := (writes p n shape i fit).1
    change (⟨child.regs.rsi, 32⟩ : Region).Contains _ at inside
    rw [output] at inside
    exact (shifted_output (e.regionsValid (eventRegion s) (by simp))).2 _ inside

theorem replay_endpoint_invoked {g table socket deadline s child}
    (e : Entry g table socket deadline s)
    (entry : Discv5.ShellEndpoint.X86_64.Entry .linux (endpointGrants g) child)
    (pc : child.rip = endpointBase s.rip)
    (link : Discv5.ShellEndpoint.X86_64.continuation child = endpointResume s.rip)
    (stable : Frame s child) (stack : child.regs.rsp = s.regs.rsp - 224)
    (input : child.regs.rdi = s.regs.rsp - 216)
    (output : child.regs.rsi = s.regs.rdx + 16) :
    ∃ (t : Cpu) (trace : List Discv5.Action.X86_64.Access), Replay s.rip (continuation s) s.regs.rsp child (trace.map Observation.endpoint) [] t ∧
      trace.length ≤ 28 ∧ EndpointExit s child t ∧ TraceWithin s (trace.map .endpoint) := by
  obtain ⟨t, trace, run, bounded, _⟩ := X86_64.Linux.discv5_shell_endpoint.equal.termination _ _ entry
  have stopped : child.rip ≠ continuation s := by
    intro equal
    have inside : (endpointText s.rip).Contains child.rip := by
      rw [pc]
      simpa only [BitVec.add_zero] using offset_in e.endpointCodeValid
        (show 0 < (endpointText s.rip).size from by change 0 < (Discv5.ShellEndpoint.X86_64.image .linux).length; decide)
    exact e.returnOutside (.inr (.inr (equal ▸ inside)))
  have exp := checked_endpoint_exit e stable entry stack output run
  have inside := checked_endpoint_trace e entry pc stack input output run
  rw [pc, link] at run
  have executed := Replay.endpoint pc stopped link stack run (Replay.done t)
  exact ⟨t, trace, by simpa only [List.append_nil] using executed, bounded, exp, inside⟩

end Discv5.ShellReceive.X86_64.Linux
