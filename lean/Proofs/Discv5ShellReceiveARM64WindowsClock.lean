import Proofs.Discv5ShellReceiveARM64WindowsPrologue
import Proofs.Discv5ShellNowARM64SystemRun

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

theorem clock_child {api table socket deadline owner child}
    (entry : Entry api table socket deadline owner) (stable : Frame owner child)
    (live : child.status = .Running) (pc : child.pc = clockPC owner.pc)
    (sp : child.sp = localBase owner) (link : ClockReturn owner (resume child))
    (completion : Discv5.ShellNow.ARM64.System.Completion) :
    let next := Discv5.ShellNow.ARM64.System.epilogueState .windows api.clock completion child
    let trace := (Discv5.ShellNow.ARM64.System.trace .windows api.clock child).map Trace.clock
    Replay api owner socket child none trace [.clock completion] next none ∧
      Discv5.ShellNow.ARM64.System.ABI child next ∧
      next.readReg64 .x0 = Discv5.ShellNow.ARM64.System.result .windows completion.value := by
  have checked := clock_entry entry stable live pc sp link
  exact ⟨.clock completion pc link sp checked (Discv5.ShellNow.ARM64.System.execute completion checked) (.done _ _),
    Discv5.ShellNow.ARM64.System.terminal_abi completion checked,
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
  obtain ⟨clock, abi, value⟩ := clock_child entry childFrame childLive childPC childSP childLink completion
  exact ⟨_, _, (prologue.append call).append clock, abi.1, abi.2.2.1.trans childSP, value⟩

end Discv5.ShellReceive.ARM64.Windows
