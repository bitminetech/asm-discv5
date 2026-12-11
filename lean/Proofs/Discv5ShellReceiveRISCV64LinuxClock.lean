import Proofs.Discv5ShellReceiveRISCV64LinuxClockPublic
import Proofs.Discv5ShellReceiveRISCV64LinuxClockPeer
import Proofs.Discv5ShellReceiveRISCV64LinuxClockGeometry
import Proofs.Discv5ShellSendRISCV64LinuxFetch
import Proofs.Discv5ShellReceiveRISCV64LinuxClockRegs

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link ClockCompletion)

local notation "ClockPlacement" => Discv5.ShellNow.LinuxRISCV64.Placement
local notation "ClockBoundary" => Discv5.ShellNow.LinuxRISCV64.LinuxRAMBoundary
local notation "ClockStable" => Discv5.ShellNow.LinuxRISCV64.Stable
local notation "ClockEntry" => Discv5.ShellNow.LinuxRISCV64.Entry
local notation "ClockCode" => Discv5.ShellNow.LinuxRISCV64.code
local notation "ClockStack" => Discv5.ShellNow.LinuxRISCV64.timespec

theorem clockRuntime {place : Placement} {initial s t : Machine}
    (outer : RuntimeStable place initial s)
    (inner : ClockStable (clockPlacement place s) (clockBase (pc initial)) s t) :
    RuntimeStable place initial t :=
  ⟨(inner.1.registers .cur_privilege rfl).trans outer.1, inner.1.tags.trans outer.2.1,
    outer.2.2.trans inner.2.1⟩

private theorem clockByteView {place : Placement} {initial s t : Machine}
    (inner : ClockStable (clockPlacement place s) (clockBase (pc initial)) s t)
    {a : Address} (inCode : (clockCode initial).Contains a) :
    (memoryView place t).byteAt a = (memoryView place s).byteAt a := by
  have same : t.mem[(place.backing a).toNat]? = s.mem[(place.backing a).toNat]? := inner.2.2 a inCode
  change t.mem[(place.backing a).toNat]?.getD 0 = s.mem[(place.backing a).toNat]?.getD 0
  rw [same]

theorem clockBoundary {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial s : Machine} (entry : Entry place table socket deadline initial)
    (outer : Frame place initial s) :
    ClockBoundary (clockPlacement place s) (clockBase (pc initial)) (wrapperStack initial) s := by
  refine {
    user := outer.1.1.trans entry.user
    profile := fun _ stable => entry.extensions _ (clockRuntime outer.1 stable)
    fetchRAM := ?_
    stackRAM := ?_
    fetchContiguous := ?_
    stackContiguous := ?_
    ordinaryCode := ?_
    ordinaryStack := ?_
    separate := ?_
    distinctStack := ?_
    fetchGrant := fun a inside => entry.exec a (clockInside inside)
    readGrant := fun a inside => entry.read a (readStackInside inside)
    writeGrant := fun a inside => entry.write a (writeStackInside inside)
    unmasked := fun _ stable a inside => entry.dataUnmasked _ (clockRuntime outer.1 stable) a (readStackInside inside)
    dataProfile := fun _ stable => entry.dataProfile _ (clockRuntime outer.1 stable) }
  · intro t stable address width widths span
    have granted := entry.fetchRAM t (clockRuntime outer.1 stable) address width widths
      (fun i hi => clockInside (span i hi))
    have bytes := Discv5.ShellSend.RISCV64.Linux.bytesViewSame (memoryView place t)
      (memoryView place s) address width (fun i hi => clockByteView stable (span i hi))
    exact ⟨granted.1, bytes ▸ granted.2⟩
  · intro t stable address span align
    exact entry.loadRAM t (clockRuntime outer.1 stable) address 8 (by simp) align
      (fun i hi => readStackInside (span i hi))
  · intro address width widths span
    have small : width ≤ 4 := by rcases widths with rfl | rfl <;> decide
    exact entry.contiguous address width (by rcases widths with rfl | rfl <;> simp) (.inl ⟨small, span⟩)
  · intro address span align
    exact entry.contiguous address 8 (by simp) (.inr (.inr ⟨align, fun i hi =>
      ⟨frame initial, by simp [readableRegions, writableRegions], clockLoanInFrame (span i hi)⟩⟩))
  · intro a inside
    exact entry.ordinaryBacking _ ⟨clockCode initial, by simp [executableRegions], inside⟩
  · intro a inside
    exact entry.ordinaryBacking _ ⟨frame initial, by simp [writableRegions], clockLoanInFrame inside⟩
  · intro a b stack code same
    apply entry.stableAliases b ⟨clockCode initial, by simp [stableRegions, executableRegions], code⟩
    exact ⟨a, writeStackInside stack, same⟩
  · intro a b first second diff
    exact entry.scratchAliases a b (writeStackInside first) (writeStackInside second) diff

private def clockRegister : Discv5.ShellNow.LinuxRISCV64.GPR → GPR
  | .zero => .zero | .ra => .ra | .t0 => .t0 | .t1 => .t1 | .t2 => .t2
  | .stack => .stack | .a7 => .a7 | .a0 => .a0 | .a1 => .a1

theorem clockEntry {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {initial : Machine} {state : RunState} (entry : Entry place table socket deadline initial)
    (before : Reached place initial state (clockBase (pc initial)))
    (stack : sp state.machine = wrapperStack initial) (returnPC : clockLink initial state.machine) :
    ClockEntry (clockPlacement place state.machine) state.machine := by
  have base : pc state.machine = clockBase (pc initial) := by simp [pc, before.address]
  have extent : (clockCode initial).Valid := entry.valid _ (by simp [stableRegions, executableRegions])
  have outer : Frame place initial state.machine := ⟨before.frame.runtime entry, before.frame.memory⟩
  have returns : ∃ offset ∈ [26, 118], link state.machine = pc initial + BitVec.ofNat 64 offset := by
    rcases returnPC with one | two
    · exact ⟨26, by simp, one⟩
    · exact ⟨118, by simp, two⟩
  obtain ⟨offset, route, ra⟩ := returns
  have small : offset < executableExtent := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at route
    rcases route with rfl | rfl <;> decide
  have even : offset % 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at route
    rcases route with rfl | rfl <;> decide
  have location := clockReturnGeometry entry small
  refine {
    ram := ?_
    image := ?_
    codeExtent := base.symm ▸ extent
    codeAlignment := base.symm ▸ clockAligned entry
    stackRoom := stack.symm ▸ (wrapperStackProperties entry).1
    stackExtent := stack.symm ▸ clockLoanValid entry
    stackAlignment := stack.symm ▸ (wrapperStackProperties entry).2
    initialPC := base.symm ▸ before.address
    registers := ?_
    returnAligned := ra.symm ▸ codeEven (pc initial) entry.codeAlignment offset even
    returnOutside := ?_
    returnExecutable := ra.symm ▸ entry.exec _ ⟨code initial, by simp [executableRegions], location.1⟩ }
  · rw [base, stack]
    exact clockBoundary entry outer
  · intro i hi
    have width := Nat.lt_of_lt_of_le hi (by decide : Discv5.ShellNow.LinuxRISCV64.imageBytes.length ≤ 52)
    have inside : (clockCode initial).Contains (clockBase (pc initial) + BitVec.ofNat 64 i) :=
      offset_in_region extent width
    change (memoryView place state.machine).byteAt (pc state.machine + BitVec.ofNat 64 i) = _
    rw [base, stableByte entry outer ⟨clockCode initial, by simp [stableRegions, executableRegions], inside⟩]
    exact entry.clockImage i hi
  · refine ⟨fun g => state.registers (clockRegister g), ?_⟩
    intro g
    have value := before.regs (clockRegister g)
    cases g <;> exact value
  · rw [base, ra]
    exact location.2

theorem completedClock {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {before : RunState}
    (entry : Entry place table socket deadline initial)
    (reached : Reached place initial before (clockBase (pc initial)))
    (stack : sp before.machine = wrapperStack initial) (returnPC : clockLink initial before.machine)
    (completion : ClockCompletion) :
    ∃ after events, Reached place initial after (link before.machine) ∧
      Discv5.ShellNow.LinuxRISCV64.finished (clockPlacement place before.machine)
        completion before.machine after.machine events ∧
      after.registers .a0 = Discv5.ShellNow.reference completion.reply ∧
      (∀ g, Discv5.ShellNow.LinuxRISCV64.volatile
        (match g with
         | .ra => .x1 | .stack => .x2 | .t0 => .x5 | .t1 => .x6 | .t2 => .x7 | .t3 => .x28
         | .t4 => .x29 | .s1 => .x9 | .a0 => .x10 | .a1 => .x11 | .a2 => .x12 | .a3 => .x13
         | .a4 => .x14 | .a5 => .x15 | .a7 => .x17 | .s2 => .x18 | .s3 => .x19 | .s4 => .x20
         | .s5 => .x21 | .s6 => .x22 | .t6 => .x31 | .zero => .x1) = false →
          after.registers g = before.registers g) ∧
      after.registers .stack = before.registers .stack ∧
      (∀ a, ¬Discv5.ShellNow.LinuxRISCV64.Owned (clockPlacement place before.machine)
        (sp before.machine) a → after.machine.mem[a.toNat]? = before.machine.mem[a.toNat]?) ∧
      after.trace = before.trace ++ events.map .clock ∧ after.effects = before.effects ++ [.clock completion] := by
  have checked := clockEntry entry reached stack returnPC
  have equal := RISCV64.Linux.discv5_shell_now.equal
  obtain ⟨final, events, finished, _⟩ := equal.termination _ completion _ checked
  obtain ⟨kept, sameSP, atReturn⟩ := equal.abi _ _ _ _ _ checked finished
  have frame := (equal.memorySafety _ _ _ _ _ checked finished).2
  have value := equal.reference _ _ _ _ _ checked finished
  obtain ⟨childRegs, known⟩ := Discv5.ShellNow.LinuxRISCV64.completed_fullRegisters checked finished
  have hasRegs (g : GPR) : ∃ word, g.read final = some word := by
    have prior := reached.regs g
    cases g
    all_goals first
      | exact ⟨childRegs .zero, known .zero⟩
      | exact ⟨childRegs .t0, known .t0⟩
      | exact ⟨childRegs .t1, known .t1⟩
      | exact ⟨childRegs .t2, known .t2⟩
      | exact ⟨childRegs .a7, known .a7⟩
      | exact ⟨childRegs .a0, known .a0⟩
      | exact ⟨childRegs .a1, known .a1⟩
      | exact ⟨before.registers .stack, sameSP.trans (reached.regs .stack)⟩
      | (simp only [GPR.read] at prior ⊢; exact ⟨_, (kept.registers _ rfl).trans prior⟩)
  let regs : Registers := fun g => (g.read final).getD 0
  have agreesFinal : agrees final regs := by
    intro g
    obtain ⟨word, h⟩ := hasRegs g
    simp only [regs, h, Option.getD_some]
  let after : RunState := ⟨final, regs, before.trace ++ events.map .clock,
    before.effects ++ [.clock completion]⟩
  have clockPC : pc before.machine = clockBase (pc initial) := by simp [pc, reached.address]
  have active : pc before.machine ≠ link initial := by
    rw [clockPC]
    intro same
    apply entry.returnOutside
    have extent := entry.valid (clockCode initial) (by simp [stableRegions, executableRegions])
    refine clockInside ?_
    rw [← same]
    have first := offset_in_region extent (i := 0) (show 0 < 52 by decide)
    change (clockCode initial).Contains (clockBase (pc initial) + 0#64) at first
    simpa only [BitVec.add_zero] using first
  have localFrame : Kept place initial before.machine final := by
    refine ⟨?_, ?_, kept.tags, kept.output, kept.counter, kept.choice⟩
    · intro reg h
      have target : Discv5.ShellNow.LinuxRISCV64.volatile reg = false := by
        cases reg <;> first | rfl | contradiction
      exact kept.registers reg target
    · intro physical outside
      apply frame physical
      rintro ⟨address, inside, backing⟩
      change (Discv5.ShellNow.LinuxRISCV64.timespec (sp before.machine)).Contains address at inside
      rw [stack] at inside
      exact outside ⟨address, writeStackInside inside, backing⟩
  have child := Replay.clock (place := place) completion _ rfl clockPC active returnPC stack checked finished (.done final)
  have mirrored : PeerPath place initial child :=
    .clock (start := clockPC) (active := active) (returns := returnPC) (stack := stack) (checked := checked)
      (child := finished) (fun _ b peer => clockPatch peer b clockPC stack checked finished)
      (clockPublic entry clockPC active returnPC stack checked finished) (.done _)
  refine ⟨after, events, ⟨atReturn, agreesFinal, reached.frame.trans localFrame, ?_, ?_⟩,
    finished, Option.some.inj ((agreesFinal .a0).symm.trans value), ?_,
    Option.some.inj ((agreesFinal .stack).symm.trans (sameSP.trans (reached.regs .stack))), frame, rfl, rfl⟩
  · simpa only [List.append_nil] using reached.replay.append child
  · simpa only [List.append_nil] using reached.peers.append mirrored
  · intro g preserved
    cases g
    all_goals first
      | contradiction
      | exact (Option.some.inj (agreesFinal .zero)).symm.trans (Option.some.inj (reached.regs .zero))
      | (apply Option.some.inj; rw [← agreesFinal, ← reached.regs];
         simp only [GPR.read]; exact kept.registers _ rfl)

end Discv5.ShellReceive.RISCV64.Linux
