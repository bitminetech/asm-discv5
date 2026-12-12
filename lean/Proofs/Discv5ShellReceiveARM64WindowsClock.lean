import Proofs.Discv5ShellReceiveARM64WindowsPrologue
import Proofs.Discv5ShellNowARM64SystemRun
import Proofs.Discv5ShellReceiveARM64WindowsInterval
import Proofs.Discv5ShellReceiveARM64WindowsIdle

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)
open Discv5.ShellSockaddr.ARM64 (observe)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def ClockReturn (owner : State) (link : Address) : Prop :=
  link = atSlot owner.pc 10 ∨ link = atSlot owner.pc 60

private theorem clock_stack_base {owner child : State} (sp : child.sp = localBase owner) :
    Discv5.ShellNow.ARM64.System.frameStart .windows child = (stack owner).base := by
  change child.sp - 64#64 - 16#64 = owner.sp - 304#64
  rw [sp, localBase, BitVec.sub_sub, BitVec.sub_sub]
  rfl

private theorem clock_entry {api table socket deadline owner child}
    (entry : Entry api table socket deadline owner) (stable : Frame owner child)
    (live : child.status = .Running) (pc : child.pc = clockPC owner.pc)
    (sp : child.sp = localBase owner) (link : ClockReturn owner (resume child)) :
    Discv5.ShellNow.ARM64.System.Entry .windows api.clock child := by
  let text := Discv5.ShellNow.ARM64.System.mainRegion .windows (clockState owner)
  let thunk := Discv5.ShellNow.ARM64.System.importRegion .windows (clockState owner)
  let iat := Discv5.ShellNow.ARM64.System.slotRegion .windows (clockState owner)
  let wrapper : Region := ⟨owner.pc, body.length⟩
  have textLinked : text ∈ linkedCode owner := by simp [text, linkedCode]
  have thunkLinked : thunk ∈ linkedCode owner := by simp [thunk, linkedCode]
  have iatStable : iat ∈ stableData owner := by simp [iat, stableData]
  have stackWrite : stack owner ∈ ownerWrites owner := by simp [ownerWrites]
  have wrapperLinked : wrapper ∈ linkedCode owner := by simp [wrapper, linkedCode, codeRegions]
  have tv := entry.regionsValid text (by simp [textLinked])
  have iv := entry.regionsValid thunk (by simp [thunkLinked])
  have sv := entry.regionsValid iat (by simp [iatStable])
  have wv := entry.regionsValid wrapper (by simp [wrapperLinked])
  have bv := entry.regionsValid (stack owner) (by simp [ownerWrites])
  have spNat : child.sp.toNat = owner.sp.toNat - 224 := by
    rw [sp, localBase, BitVec.toNat_sub_of_le (by change 224 ≤ owner.sp.toNat; have := entry.stackRoom; omega)]
    rfl
  have frameBase := clock_stack_base sp
  have memorySlot : child.mem.read64 iat.base = api.clock := by
    change child.mem.read64 iat.base = _
    rw [← entry.clockIAT]
    apply read64_same
    intro j fit
    exact stable.1 _ (fun out h => entry.immutable iat (by simp [iatStable]) out h _ (offset_in sv fit))
  have addr : child.pc = (clockState owner).pc := pc
  have member : wrapper.Contains (resume child) := by
    rcases link with h | h <;> rw [h]
    · exact offset_in wv (i := 40) (by change 40 < body.length; decide)
    · exact offset_in wv (i := 240) (by change 240 < body.length; decide)
  have returnLoaded : (resume child).toNat % 4 = 0 ∧ child.mem.canExec (resume child) 4 = true := by
    have loaded := loaded_wrapper entry stable
    rcases link with h | h <;> rw [h]
    · exact ⟨(loaded ⟨10, by decide⟩).1, (loaded ⟨10, by decide⟩).2.1⟩
    · exact ⟨(loaded ⟨60, by decide⟩).1, (loaded ⟨60, by decide⟩).2.1⟩
  have outsideText : ¬text.Contains (resume child) := by
    intro hit
    have clockNat : (clockPC owner.pc).toNat = owner.pc.toNat - 0x330 :=
      BitVec.toNat_sub_of_le (by change 0x330 ≤ owner.pc.toNat; have := entry.codeRoom; omega)
    have near := hit.2
    change (resume child).toNat < (clockPC owner.pc).toNat +
      (Discv5.ShellNow.ARM64.System.image .windows).length at near
    rw [clockNat] at near
    have high : owner.pc.toNat ≤ (resume child).toNat := member.1
    have room := entry.codeRoom
    have width : (Discv5.ShellNow.ARM64.System.image .windows).length < 0x330 := by decide
    omega
  have outsideThunk : ¬thunk.Contains (resume child) := by
    intro hit
    let j := (resume child).toNat - thunk.base.toNat
    have range : thunk.base.toNat ≤ (resume child).toNat ∧
        (resume child).toNat < thunk.base.toNat + 12 := hit
    have small : j < 12 := by dsimp [j]; omega
    have jNat : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have addr : resume child = thunk.base + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, jNat,
        show thunk.base.toNat + j = (resume child).toNat by dsimp [j]; omega,
        Nat.mod_eq_of_lt (resume child).isLt]
    have base : thunk.base = owner.pc + 0xb70#64 := by
      change owner.pc - 0x330#64 + 28#64 + 0xe84#64 = _
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [base, BitVec.add_assoc] at addr
    rcases link with h | h <;> rw [h] at addr <;>
      have eq := congrArg BitVec.toNat ((BitVec.add_right_inj owner.pc).mp addr) <;>
      rw [BitVec.toNat_add, jNat, show (0xb70#64).toNat = 0xb70 from rfl, Nat.mod_eq_of_lt (by omega)] at eq
    · change 40 = 0xb70 + j at eq
      omega
    · change 240 = 0xb70 + j at eq
      omega
  have apiMember : api.clock ∈ [api.clock, api.poll, api.receive, api.error, resume owner] := by simp
  have apiApart := (entry.apiApart api.clock (by simp)).2
  have apiExec : child.mem.canExec api.clock 4 = true := by
    apply Eq.trans _ (entry.apiCode _ apiMember).2
    apply Discv5.ENREndpoint.ARM64.allPerm_same
    intro j fits
    exact stable.1 _ (fun out h => entry.executableStable _ apiMember out h j fits)
  refine ⟨?_, ?_, live, ?_, ?_, ?_, ?_, ?_, apiExec, (entry.apiCode _ apiMember).1,
    ?_, ?_, ?_, ?_, ?_, ?_, returnLoaded.2, returnLoaded.1, ?_⟩
  · rw [pc]
    apply stable_loaded entry stable _ entry.clockLoaded
    exact textLinked
  · rw [pc]
    apply stable_loaded entry stable _ entry.clockThunkLoaded
    exact thunkLinked
  · simpa only [Discv5.ShellNow.ARM64.System.mainRegion, addr] using tv
  · simpa only [Discv5.ShellNow.ARM64.System.importRegion, addr] using iv
  · simpa only [Discv5.ShellNow.ARM64.System.slotRegion, addr] using sv
  · rw [addr]
    exact stable.2.2 _ _ (entry.reads iat (by simp [iatStable]))
  · rw [addr]
    exact memorySlot
  · simp only [Discv5.ShellNow.ARM64.System.mainRegion, Discv5.ShellNow.ARM64.System.importRegion, addr]
    exact ⟨apiApart text (by simp [textLinked]), apiApart thunk (by simp [thunkLinked])⟩
  · rw [spNat]
    change 80 ≤ _
    have := entry.stackRoom
    omega
  · rw [spNat]
    have := entry.stackRoom
    have := entry.stackAlignment
    omega
  · rw [frameBase]
    have grant := stack_reads entry stable 0 80 (by change 80 ≤ 304; decide)
    change Reads owner child ((stack owner).base + 0#64) 80 at grant
    rw [BitVec.add_zero] at grant
    exact grant.2
  · rw [frameBase]
    have grant := stack_loan entry stable 0 80 (by decide)
    change Writes owner child ((stack owner).base + 0#64) 80 at grant
    rw [BitVec.add_zero] at grant
    exact grant.2
  · intro a atStack
    rw [frameBase] at atStack
    obtain ⟨j, jFits, rfl⟩ := atStack
    have inside := offset_in bv (i := j) (by change j < 304; change j < 80 at jFits; omega)
    simp only [Discv5.ShellNow.ARM64.System.mainRegion, Discv5.ShellNow.ARM64.System.importRegion,
      Discv5.ShellNow.ARM64.System.slotRegion, addr]
    exact ⟨fun h => entry.immutable text (by simp [textLinked]) _ stackWrite _ h inside,
      fun h => entry.immutable thunk (by simp [thunkLinked]) _ stackWrite _ h inside,
      fun h => entry.immutable iat (by simp [iatStable]) _ stackWrite _ h inside⟩
  · simp only [Discv5.ShellNow.ARM64.System.mainRegion, Discv5.ShellNow.ARM64.System.importRegion, addr]
    exact ⟨outsideText, outsideThunk, fun eq => apiApart wrapper (by simp [wrapperLinked]) (eq ▸ member)⟩

def firstClockState (owner s : State) : State :=
  (s.writeReg64 .lr (atSlot owner.pc 10)).setPC (clockPC owner.pc)

theorem first_clock_call {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (pc : s.pc = pcAt owner.pc ⟨9, by decide⟩) :
    ∃ trace, Replay api owner socket s none trace [] (firstClockState owner s) none ∧ trace.length = 1 := by
  have step : (program owner.pc).evalInst (.bl (-852#64)) s = firstClockState owner s := by
    change ((s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + (-852#64))) = _
    have ret : s.pc + 4 = atSlot owner.pc 10 := by
      rw [pc]
      change owner.pc + 36#64 + 4#64 = owner.pc + 40#64
      rw [BitVec.add_assoc]
      rfl
    have dest : s.pc + (-852#64) = clockPC owner.pc := by
      rw [pc]
      change owner.pc + 36#64 + (-852#64) = owner.pc - 816#64
      rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    rw [ret, dest]
    rfl
  exact arithmetic_step entry stable live ⟨9, by decide⟩ pc (by decide +kernel)
    (by constructor <;> simp [observe]) step

private theorem clock_frame {api table socket deadline owner child}
    (entry : Entry api table socket deadline owner) (stable : Frame owner child)
    (sp : child.sp = localBase owner)
    (completion : Discv5.ShellNow.ARM64.System.Completion) :
    let next := Discv5.ShellNow.ARM64.System.epilogueState .windows api.clock completion child
    Frame owner next := by
  let next := Discv5.ShellNow.ARM64.System.epilogueState .windows api.clock completion child
  have base := clock_stack_base sp
  have valid := entry.regionsValid (stack owner) (by simp [ownerWrites])
  have span : ∀ a, Discv5.ShellNow.ARM64.System.FrameByte .windows child a → (stack owner).Contains a := by
    intro a touched
    rcases touched with h | h
    · obtain ⟨j, fits, rfl⟩ := h
      have saved : Discv5.ShellNow.ARM64.System.stack child = (stack owner).base + 16#64 := by
        change child.sp - 64#64 = (stack owner).base + 16#64
        rw [sp, localBase, BitVec.sub_sub]
        change owner.sp - 288#64 = owner.sp - 304#64 + 16#64
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rw [saved, BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact offset_in valid (by change 16 + j < 304; omega)
    · obtain ⟨j, fits, rfl⟩ := h
      rw [show Discv5.ShellNow.ARM64.System.output child = (stack owner).base from base]
      exact offset_in valid (by change j < 304; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro a outside
    have outsideChild : ¬ Discv5.ShellNow.ARM64.System.FrameByte .windows child a :=
      fun used => outside _ (by simp [ownerWrites]) (span _ used)
    exact (Discv5.ShellNow.ARM64.System.terminal_frame .windows api.clock completion child _
      outsideChild).trans (stable.1 a outside)
  · intro a
    have perm := (Discv5.ShellNow.ARM64.System.output_frame child completion.value).2 a
    exact perm.trans (stable.2.1 a)
  · intro a n granted
    have read := stable.2.2 a n granted
    change ((Discv5.ShellNow.ARM64.System.saved child 4).mem.write64
      (Discv5.ShellNow.ARM64.System.output child) completion.value).canRead a n = true
    apply Discv5.ShellReceive.ARM64.Linux.word_readable
    change (child.mem.writeBytes (Discv5.ShellNow.ARM64.System.stack child)
      (Discv5.Bucket.ARM64.savedBytes child 4)).canRead a n = true
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ read

theorem clock_child {api table socket deadline owner child}
    (entry : Entry api table socket deadline owner) (stable : Frame owner child)
    (live : child.status = .Running) (pc : child.pc = clockPC owner.pc)
    (sp : child.sp = localBase owner) (link : ClockReturn owner (resume child))
    (completion : Discv5.ShellNow.ARM64.System.Completion) :
    let next := Discv5.ShellNow.ARM64.System.epilogueState .windows api.clock completion child
    let trace := (Discv5.ShellNow.ARM64.System.trace .windows api.clock child).map Trace.clock
    Replay api owner socket child none trace [.clock completion] next none ∧
      Discv5.ShellNow.ARM64.System.ABI child next ∧ Frame owner next ∧
      next.readReg64 .x0 = Discv5.ShellNow.ARM64.System.result .windows completion.value := by
  have checked := clock_entry entry stable live pc sp link
  exact ⟨.clock completion pc link sp checked (Discv5.ShellNow.ARM64.System.execute completion checked) (.done _ _),
    Discv5.ShellNow.ARM64.System.terminal_abi completion checked, clock_frame entry stable sp completion,
    Discv5.ShellNow.ARM64.System.terminal_result .windows api.clock completion child⟩

theorem first_clock {api table socket deadline owner}
    (entry : Entry api table socket deadline owner)
    (completion : Discv5.ShellNow.ARM64.System.Completion) :
    ∃ trace next, Replay api owner socket owner none trace [.clock completion] next none ∧
      next.pc = atSlot owner.pc 10 ∧ next.sp = localBase owner ∧
      next.readReg64 .x0 = Discv5.ShellNow.ARM64.System.result .windows completion.value := by
  let child := firstClockState owner (parkedEvent owner)
  obtain ⟨headTrace, prologue, _, stable, _, live, pc, sp, _, _, _⟩ := prepare entry
  obtain ⟨callTrace, call, _⟩ := first_clock_call entry stable live pc
  have childFrame : Frame owner child := frame_same_memory rfl stable
  have childLive : child.status = .Running := live
  have childPC : child.pc = clockPC owner.pc := rfl
  have childSP : child.sp = localBase owner := sp
  have childLink : ClockReturn owner (resume child) := .inl rfl
  obtain ⟨clock, abi, _, value⟩ := clock_child entry childFrame childLive childPC childSP childLink completion
  exact ⟨_, _, (prologue.append call).append clock, abi.1, abi.2.2.1.trans childSP, value⟩

def confirmClockState (owner s : State) : State :=
  (s.writeReg64 .lr (atSlot owner.pc 60)).setPC (clockPC owner.pc)

theorem confirm_clock_call {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (pc : s.pc = pcAt owner.pc ⟨59, by decide⟩) :
    ∃ trace, Replay api owner socket s none trace [] (confirmClockState owner s) none ∧ trace.length = 1 := by
  have step : (program owner.pc).evalInst (.bl (-1052#64)) s = confirmClockState owner s := by
    change ((s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + (-1052#64))) = _
    have ret : s.pc + 4 = atSlot owner.pc 60 := by
      rw [pc]
      change owner.pc + 236#64 + 4#64 = owner.pc + 240#64
      rw [BitVec.add_assoc]
      rfl
    have dest : s.pc + (-1052#64) = clockPC owner.pc := by
      rw [pc]
      change owner.pc + 236#64 + (-1052#64) = owner.pc - 816#64
      rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    rw [ret, dest]
    rfl
  exact arithmetic_step entry stable live ⟨59, by decide⟩ pc (by decide +kernel)
    (by constructor <;> simp [observe]) step

private theorem saved_above_clock {api table socket deadline owner child}
    (entry : Entry api table socket deadline owner) (sp : child.sp = localBase owner)
    {off j : Nat} (fits : off + 8 ≤ 64) (jf : j < 8) :
    ¬Discv5.ShellNow.ARM64.System.FrameByte .windows child
      (savedBase owner + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have room := entry.stackRoom
  have limit := owner.sp.isLt
  have lower : child.sp.toNat = owner.sp.toNat - 224 := by
    rw [sp, localBase, BitVec.toNat_sub_of_le (by change 224 ≤ owner.sp.toNat; omega)]
    rfl
  have saveNat : (savedBase owner + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat =
      owner.sp.toNat - 64 + (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, savedBase,
      BitVec.toNat_sub_of_le (by change 64 ≤ owner.sp.toNat; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show off + j < 2^64 by omega)]
    change (owner.sp.toNat - 64 + (off + j)) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  intro used
  rcases used with h | h
  · obtain ⟨k, kf, same⟩ := h
    have kn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have eq := congrArg BitVec.toNat same
    rw [saveNat, Discv5.ShellNow.ARM64.System.stack, BitVec.toNat_add,
      BitVec.toNat_sub_of_le (by change 64 ≤ child.sp.toNat; omega),
      kn] at eq
    change owner.sp.toNat - 64 + (off + j) = (child.sp.toNat - 64 + k) % 2^64 at eq
    rw [lower, Nat.mod_eq_of_lt (by omega)] at eq
    omega
  · obtain ⟨k, kf, same⟩ := h
    have kn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have eq := congrArg BitVec.toNat same
    rw [saveNat, show Discv5.ShellNow.ARM64.System.output child = (stack owner).base from clock_stack_base sp,
      BitVec.toNat_add, kn] at eq
    change owner.sp.toNat - 64 + (off + j) = ((owner.sp - 304#64).toNat + k) % 2^64 at eq
    rw [BitVec.toNat_sub_of_le (by change 304 ≤ owner.sp.toNat; omega)] at eq
    change owner.sp.toNat - 64 + (off + j) = (owner.sp.toNat - 304 + k) % 2^64 at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega

private theorem clock_preserves_savedWord {api table socket deadline owner child}
    (entry : Entry api table socket deadline owner) (sp : child.sp = localBase owner)
    (c : Discv5.ShellNow.ARM64.System.Completion) (off : Nat) (fits : off + 8 ≤ 64) :
    let a := savedBase owner + BitVec.ofNat 64 off
    (Discv5.ShellNow.ARM64.System.epilogueState .windows api.clock c child).mem.read64 a =
      child.mem.read64 a := by
  apply read64_same
  intro j jf
  exact Discv5.ShellNow.ARM64.System.terminal_frame .windows api.clock c child _
    (saved_above_clock entry sp fits jf)

private theorem load_deadline {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (slot : Slot) (pc : s.pc = pcAt owner.pc slot)
    (ptr : s.readReg64 (.gpr 20) = (deadlineWord owner).base)
    (decoded : decode words[slot.val] = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0))) :
    let t := (s.writeReg64 (.gpr 9) deadline.toBitVec).advancePC
    ∃ trace, Replay api owner socket s none trace [] t none ∧ trace.length = 1 := by
  let instr := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)
  let region := deadlineWord owner
  have valid := entry.regionsValid region (by simp [region, stableData])
  have a : s.readReg64 (.gpr 20) + 0#64 = region.base := by rw [BitVec.add_zero]; exact ptr
  have grant : Reads owner s region.base 8 := by
    refine ⟨fun j jf => ⟨region, by simp [region, ownerReads], offset_in valid jf⟩, ?_⟩
    exact stable.2.2 _ _ (entry.reads region (by simp [region, stableData]))
  have value : s.mem.read64 region.base = deadline.toBitVec := by
    rw [← entry.deadline]
    apply read64_same
    intro j jf
    exact stable.1 _ (fun out allowed =>
      entry.immutable region (by simp [region, stableData]) out allowed _ (offset_in valid jf))
  have loan : AccessLoan owner s instr := by
    constructor
    · intro p width seen
      change some (s.readReg64 (.gpr 20) + 0#64, 8) = some (p, width) at seen
      rw [a, Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact grant
    · intro p width seen
      contradiction
  have step : (program owner.pc).evalInst instr s = (s.writeReg64 (.gpr 9) deadline.toBitVec).advancePC := by
    have read : s.mem.canRead (s.readReg64 (.gpr 20) + 0#64) 8 = true := by rw [a]; exact grant.2
    change (Discv5.Action.ARM64.program owner.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0#64)) s = _
    rw [Discv5.Action.ARM64.load_gpr _ _ _ _ _ read, a, value]
  exact arithmetic_step entry stable live slot pc decoded loan step

theorem first_clock_and_inputs {api table socket deadline owner}
    (entry : Entry api table socket deadline owner)
    (completion : Discv5.ShellNow.ARM64.System.Completion) :
    ∃ (t : State) (trace : List Trace),
      Replay api owner socket owner none trace [.clock completion] t none ∧ trace.length ≤ 32 ∧
      Frame owner t ∧ SavedRegisters owner t ∧ t.status = .Running ∧ t.pc = pcAt owner.pc ⟨11, by decide⟩ ∧
      t.sp = localBase owner ∧ t.readReg64 (.gpr 19) = (context owner).base ∧
      t.readReg64 (.gpr 20) = (deadlineWord owner).base ∧ t.readReg64 (.gpr 21) = (event owner).base ∧
      t.readReg64 (.gpr 9) = deadline.toBitVec ∧
      t.readReg64 .x0 = Discv5.ShellNow.ARM64.System.result .windows completion.value := by
  let pre := parkedEvent owner
  let child := firstClockState owner pre
  let sample := Discv5.ShellNow.ARM64.System.epilogueState .windows api.clock completion child
  obtain ⟨headTrace, prologue, headLen, stable, saved, live, pc, sp, src, deadlinePtr, output⟩ := prepare entry
  obtain ⟨callTrace, call, callLen⟩ := first_clock_call entry stable live pc
  obtain ⟨clock, abi, sampleFrame, value⟩ :=
    clock_child (child := child) entry stable live rfl sp (.inl rfl) completion
  have sampleSP : sample.sp = localBase owner := abi.2.2.1.trans sp
  have sampleSrc : sample.readReg64 (.gpr 19) = (context owner).base :=
    (abi.2.2.2.1 19 (by decide)).trans src
  have sampleDeadline : sample.readReg64 (.gpr 20) = (deadlineWord owner).base :=
    (abi.2.2.2.1 20 (by decide)).trans deadlinePtr
  have sampleOutput : sample.readReg64 (.gpr 21) = (event owner).base :=
    (abi.2.2.2.1 21 (by decide)).trans output
  have samplePC : sample.pc = pcAt owner.pc ⟨10, by decide⟩ := abi.1
  have sampleSaved : SavedRegisters owner sample := by
    obtain ⟨fp, l, r19, r20, r21, r22, r23, r24⟩ := saved
    have word (off : Nat) (fits : off + 8 ≤ 64) :=
      clock_preserves_savedWord (child := child) entry sp completion off fits
    have a := word 0 (by decide)
    simp only [BitVec.add_zero] at a
    exact ⟨a.trans fp, (word 8 (by decide)).trans l, (word 16 (by decide)).trans r19,
      (word 24 (by decide)).trans r20, (word 32 (by decide)).trans r21,
      (word 40 (by decide)).trans r22, (word 48 (by decide)).trans r23, (word 56 (by decide)).trans r24⟩
  obtain ⟨loadTrace, load, loadLen⟩ :=
    load_deadline entry sampleFrame abi.2.1 ⟨10, by decide⟩ samplePC sampleDeadline (by decide +kernel)
  let t := (sample.writeReg64 (.gpr 9) deadline.toBitVec).advancePC
  have tPC : t.pc = pcAt owner.pc ⟨11, by decide⟩ := by
    change sample.pc + 4#64 = _
    rw [samplePC]
    simp [pcAt, BitVec.add_assoc]
  have keep (u : State) (v : Address) :
      let w := (u.writeReg64 (.gpr 9) v).advancePC
      w.status = u.status ∧ w.sp = u.sp ∧ w.mem = u.mem ∧
      w.readReg64 (.gpr 19) = u.readReg64 (.gpr 19) ∧
      w.readReg64 (.gpr 20) = u.readReg64 (.gpr 20) ∧
      w.readReg64 (.gpr 21) = u.readReg64 (.gpr 21) ∧
      w.readReg64 (.gpr 9) = v ∧ w.readReg64 .x0 = u.readReg64 .x0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ready, stackPtr, memory, contextPtr, inputPtr, eventPtr, deadlineValue, nowValue⟩ := keep sample deadline.toBitVec
  have tFrame := frame_same_memory memory.symm sampleFrame
  have tSaved : SavedRegisters owner t := by simpa only [SavedRegisters, memory] using sampleSaved
  refine ⟨t, _, (((prologue.append call).append clock).append load), ?_, tFrame, tSaved,
    ready.trans abi.2.1, tPC, stackPtr.trans sampleSP, contextPtr.trans sampleSrc,
    inputPtr.trans sampleDeadline, eventPtr.trans sampleOutput, deadlineValue, nowValue.trans value⟩
  simp only [List.length_append, List.length_map, headLen, callLen, loadLen]
  have count := Discv5.ShellNow.ARM64.System.trace_length .windows api.clock child
  change (Discv5.ShellNow.ARM64.System.trace .windows api.clock child).length ≤ 21 at count
  omega

theorem confirm_clock_and_return {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner)
    (pc : s.pc = pcAt owner.pc ⟨59, by decide⟩)
    (output : s.readReg64 (.gpr 21) = (event owner).base)
    (deadlinePtr : s.readReg64 (.gpr 20) = (deadlineWord owner).base)
    (initial : s.readReg64 (.gpr 23) = 0) (saved : SavedRegisters owner s)
    (completion : Discv5.ShellNow.ARM64.System.Completion) :
    ∃ out trace, Replay api owner socket s none trace [.clock completion] out none ∧
      trace.length ≤ 39 ∧ Returned owner out ∧ out.mem.read64 (event owner).base = 24 ∧
      out.mem.read64 ((event owner).base + 8) = 8 ∧ out.mem.read64 ((event owner).base + 16) =
        (if deadline.toNat ≤ (Discv5.ShellNow.ARM64.System.result .windows completion.value).toNat
          then 0 else 1237) := by
  let child := confirmClockState owner s
  obtain ⟨callTrace, call, callCount⟩ := confirm_clock_call entry stable live pc
  have childFrame : Frame owner child := frame_same_memory rfl stable
  have childLive : child.status = .Running := live
  have childPC : child.pc = clockPC owner.pc := rfl
  have childSP : child.sp = localBase owner := sp
  have childLink : ClockReturn owner (resume child) := .inr rfl
  let sample := Discv5.ShellNow.ARM64.System.epilogueState .windows api.clock completion child
  obtain ⟨clock, abi, sampleFrame, value⟩ := clock_child entry childFrame childLive childPC childSP childLink completion
  have sampleDeadline : sample.readReg64 (.gpr 20) = (deadlineWord owner).base :=
    (abi.2.2.2.1 20 (by decide)).trans deadlinePtr
  have sampleOutput : sample.readReg64 (.gpr 21) = (event owner).base :=
    (abi.2.2.2.1 21 (by decide)).trans output
  have sampleError : sample.readReg64 (.gpr 23) = 0 := (abi.2.2.2.1 23 (by decide)).trans initial
  have samplePC : sample.pc = pcAt owner.pc ⟨60, by decide⟩ := abi.1
  have sampleSaved : SavedRegisters owner sample := by
    simp only [SavedRegisters] at saved ⊢
    obtain ⟨fp, l, r19, r20, r21, r22, r23, r24⟩ := saved
    have word (off : Nat) (fits : off + 8 ≤ 64) := clock_preserves_savedWord entry childSP completion off fits
    have a := word 0 (by decide)
    simp only [BitVec.add_zero] at a
    exact ⟨a.trans fp, (word 8 (by decide)).trans l, (word 16 (by decide)).trans r19,
      (word 24 (by decide)).trans r20, (word 32 (by decide)).trans r21, (word 40 (by decide)).trans r22,
      (word 48 (by decide)).trans r23, (word 56 (by decide)).trans r24⟩
  let t := (sample.writeReg64 (.gpr 9) deadline.toBitVec).advancePC
  obtain ⟨loadTrace, load, loadCount⟩ := load_deadline entry sampleFrame abi.2.1 ⟨60, by decide⟩ samplePC sampleDeadline (by decide +kernel)
  have tPC : t.pc = pcAt owner.pc ⟨61, by decide⟩ := by
    change sample.pc + 4#64 = _
    rw [samplePC]
    simp [pcAt, BitVec.add_assoc]
  have tFrame : Frame owner t := frame_same_memory rfl sampleFrame
  have statusSame (state : State) (v : Address) :
      ((state.writeReg64 (.gpr 9) v).advancePC).status = state.status := rfl
  have tStatus : t.status = sample.status := statusSame sample _
  have tLive : t.status = .Running := tStatus.trans abi.2.1
  have errorSame (state : State) (v : Address) :
      ((state.writeReg64 (.gpr 9) v).advancePC).readReg64 (.gpr 23) = state.readReg64 (.gpr 23) := rfl
  have tError : t.readReg64 (.gpr 23) = 0 := (errorSame sample _).trans sampleError
  obtain ⟨confirmTrace, confirm, confirmCount, mem, running, ptr, outPtr, diagnostic, nextPC⟩ :=
    confirm_deadline_replay entry tFrame tLive tError tPC
  have checkedFrame : Frame owner (confirmDeadline owner.pc t) := frame_same_memory mem.symm tFrame
  have checkedSaved : SavedRegisters owner (confirmDeadline owner.pc t) := by
    simp only [SavedRegisters]
    rw [mem]
    exact sampleSaved
  have returnedSP : (confirmDeadline owner.pc t).sp = localBase owner :=
    ptr.trans (abi.2.2.1.trans childSP)
  have outputSame (state : State) (v : Address) :
      ((state.writeReg64 (.gpr 9) v).advancePC).readReg64 (.gpr 21) = state.readReg64 (.gpr 21) := rfl
  have tOutput : t.readReg64 (.gpr 21) = (event owner).base := (outputSame sample _).trans sampleOutput
  obtain ⟨out, closeTrace, close, closeCount, returned, _, size, kind, valueWord⟩ :=
    publish_idle_and_return entry checkedFrame running (outPtr.trans tOutput) nextPC checkedSaved returnedSP
  rw [outPtr, tOutput] at size kind valueWord
  have deadlineLoaded (state : State) (v : Address) :
      ((state.writeReg64 (.gpr 9) v).advancePC).readReg64 (.gpr 9) = v := rfl
  have deadlineWord : t.readReg64 (.gpr 9) = deadline.toBitVec := deadlineLoaded sample _
  have nowSame (state : State) (v : Address) :
      ((state.writeReg64 (.gpr 9) v).advancePC).readReg64 .x0 = state.readReg64 .x0 := rfl
  have now : t.readReg64 .x0 = Discv5.ShellNow.ARM64.System.result .windows completion.value :=
    (nowSame sample _).trans value
  rw [diagnostic, deadlineWord, now] at valueWord
  refine ⟨out, _, ((((call.append clock).append load).append confirm).append close),
    ?_, returned, size, kind, valueWord⟩
  simp only [List.length_append, List.length_map, callCount, loadCount, closeCount]
  have count := Discv5.ShellNow.ARM64.System.trace_length .windows api.clock child
  change (Discv5.ShellNow.ARM64.System.trace .windows api.clock child).length ≤ 21 at count
  omega

end Discv5.ShellReceive.ARM64.Windows
