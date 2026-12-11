import Proofs.Discv5ShellReceiveRISCV64LinuxWaitPlan

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellSend.RISCV64.Linux (bytesViewSame)

set_option maxRecDepth 13000
set_option maxHeartbeats 1200000

def senderPointer (initial : Machine) : Address := (frame initial).base + 80#64

def senderLengthPointer (initial : Machine) : Address := (frame initial).base + 208#64

structure ReceiveReady (place : Placement) (initial : Machine) (original : Registers)
    (socket : Socket) (before state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 57)
  arguments : Arguments initial state.registers
  number : (receiveCall place state.machine).number = 207
  descriptor : (receiveCall place state.machine).descriptor = socket.descriptor.toBitVec
  buffer : (receiveCall place state.machine).buffer = (eventStorage initial).base + 56
  capacity : (receiveCall place state.machine).capacity = 1280
  flags : (receiveCall place state.machine).flags = 64
  sender : (receiveCall place state.machine).sender = senderPointer initial
  length : (receiveCall place state.machine).lengthWord = senderLengthPointer initial
  senderCapacity : (receiveCall place state.machine).senderCapacity = 128
  saved : SavedFrame place initial state.machine original
  traceBound : state.trace.length ≤ before.trace.length + 9
  effects : state.effects = before.effects

theorem receiveReady {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {before : RunState} (entry : Entry place table socket deadline initial)
    (ready : WaitReady place initial original .ready before) :
    ∃ next, ReceiveReady place initial original socket before next := by
  let base := pc initial
  let s48 := before
  have r48 : Reached place initial s48 (sitePC base 48) := ready.reached
  have stack48 : s48.registers .stack = wrapperStack initial := ready.arguments.stack
  have edge48 : nextPC base 48 s48.registers = sitePC base 49 := by
    change (base + 132#64) + 4#64 = base + 136#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s49, e49⟩ := continueAt entry 48 r48
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge48
  have stack49 : s49.registers .stack = wrapperStack initial :=
    (congrFun e49.registers .stack).trans stack48
  have edge49 : nextPC base 49 s49.registers = sitePC base 50 := by
    change (base + 136#64) + 2#64 = base + 138#64
    rw [BitVec.add_assoc]
    rfl
  have store49 : StoreGranted initial ((operation 49).writeAddress s49.registers) := by
    change StoreGranted initial (some (s49.registers .stack + 192#64, 4))
    rw [stack49, frameOffset]
    exact frameStoreGrant entry (offset := 208) (by simp) (by decide) (by decide)
  obtain ⟨s50, e50⟩ := continueAt entry 49 e49.reached
    (by intro h; cases h) rfl (noLoad initial) store49 True.intro (by intro h; cases h) edge49
  have stack50 : s50.registers .stack = wrapperStack initial :=
    (congrFun e50.registers .stack).trans stack49
  have edge50 : nextPC base 50 s50.registers = sitePC base 51 := by
    change (base + 138#64) + 2#64 = base + 140#64
    rw [BitVec.add_assoc]
    rfl
  have load50 : LoadGranted initial ((operation 50).readAddress s50.registers) := by
    have context : s50.registers .s1 = (context initial).base := by
      rw [e50.registers, e49.registers]
      exact ready.arguments.context
    change LoadGranted initial (some (s50.registers .s1 + 0#64))
    rw [context, BitVec.add_zero]
    exact socketLoadGrant entry
  obtain ⟨s51, e51⟩ := continueAt entry 50 e50.reached
    (by intro h; cases h) rfl load50 (noStore initial) True.intro (by intro h; cases h) edge50
  have stack51 : s51.registers .stack = wrapperStack initial :=
    (congrFun e51.registers .stack).trans stack50
  have edge51 : nextPC base 51 s51.registers = sitePC base 52 := by
    change (base + 140#64) + 4#64 = base + 144#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s52, e52⟩ := continueAt entry 51 e51.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge51
  have stack52 : s52.registers .stack = wrapperStack initial :=
    (congrFun e52.registers .stack).trans stack51
  have edge52 : nextPC base 52 s52.registers = sitePC base 53 := by
    change (base + 144#64) + 4#64 = base + 148#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s53, e53⟩ := continueAt entry 52 e52.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge52
  have stack53 : s53.registers .stack = wrapperStack initial :=
    (congrFun e53.registers .stack).trans stack52
  have edge53 : nextPC base 53 s53.registers = sitePC base 54 := by
    change (base + 148#64) + 4#64 = base + 152#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s54, e54⟩ := continueAt entry 53 e53.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge53
  have stack54 : s54.registers .stack = wrapperStack initial :=
    (congrFun e54.registers .stack).trans stack53
  have edge54 : nextPC base 54 s54.registers = sitePC base 55 := by
    change (base + 152#64) + 2#64 = base + 154#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s55, e55⟩ := continueAt entry 54 e54.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge54
  have stack55 : s55.registers .stack = wrapperStack initial :=
    (congrFun e55.registers .stack).trans stack54
  have edge55 : nextPC base 55 s55.registers = sitePC base 56 := by
    change (base + 154#64) + 2#64 = base + 156#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s56, e56⟩ := continueAt entry 55 e55.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge55
  have edge56 : nextPC base 56 s56.registers = sitePC base 57 := by
    change (base + 156#64) + 4#64 = base + 160#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s57, e57⟩ := continueAt entry 56 e56.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge56
  have lengthValue : s49.registers .t0 = 128#64 := by
    rw [e49.registers]
    change s48.registers .zero + 128#64 = _
    rw [(Option.some.inj (r48.regs .zero)).symm, BitVec.zero_add]
  have written : s50.machine.mem =
      (writeRAM s49.machine (place.backing (senderLengthPointer initial)) 4 128).mem := by
    rw [e50.memory]
    change (writeRAM s49.machine (place.backing (s49.registers .stack + 192#64)) 4
      ((s49.registers .t0).setWidth 32)).mem = _
    rw [stack49, frameOffset, lengthValue]
    rfl
  have tailMem := e57.memory.trans (e56.memory.trans (e55.memory.trans (e54.memory.trans
    (e53.memory.trans (e52.memory.trans e51.memory)))))
  have saved := ((ready.saved.sameMemory e49.memory).storeScratch entry (offset := 208) (width := 4)
    (by simp) (by decide) (by decide) (by decide) written).sameMemory tailMem
  have lengthBytes := writeChunk entry (width := 4) (by simp)
    (frameStoreGrant entry (offset := 208) (by simp) (by decide) (by decide)) written
  have args : Arguments initial s57.registers := by
    rw [e57.registers, e56.registers, e55.registers, e54.registers, e53.registers, e52.registers, e51.registers,
      e50.registers, e49.registers]
    exact argsOfUnchanged ready.arguments rfl rfl rfl rfl
  have fd : s57.registers .a0 = socket.descriptor.toBitVec := by
    rw [e57.registers, e56.registers, e55.registers, e54.registers, e53.registers, e52.registers, e51.registers]
    change mappedBytes (memoryView place s50.machine) (s50.registers .s1 + 0#64) 8 = _
    have context : s50.registers .s1 = (context initial).base := by
      rw [e50.registers, e49.registers]
      exact ready.arguments.context
    rw [context, BitVec.add_zero]
    exact socketWordStable entry e50.reached.frame
  have buf : s57.registers .a1 = (eventStorage initial).base + 56 := by
    rw [e57.registers, e56.registers, e55.registers, e54.registers, e53.registers, e52.registers]
    change s51.registers .s3 + 56#64 = _
    rw [show s51.registers .s3 = (eventStorage initial).base by
      rw [e51.registers, e50.registers, e49.registers]; exact ready.arguments.event]
    rfl
  have cap : s57.registers .a2 = 1280#64 := by
    rw [e57.registers, e56.registers, e55.registers, e54.registers, e53.registers]
    change s52.registers .zero + 1280#64 = _
    rw [(Option.some.inj (e52.reached.regs .zero)).symm, BitVec.zero_add]
  have flags : s57.registers .a3 = 64#64 := by
    rw [e57.registers, e56.registers, e55.registers, e54.registers]
    change s53.registers .zero + 64#64 = _
    rw [(Option.some.inj (e53.reached.regs .zero)).symm, BitVec.zero_add]
  have source : s57.registers .a4 = senderPointer initial := by
    rw [e57.registers, e56.registers, e55.registers]
    change s54.registers .stack + 64#64 = _
    rw [stack54, frameOffset]
    rfl
  have length : s57.registers .a5 = senderLengthPointer initial := by
    rw [e57.registers, e56.registers]
    change s55.registers .stack + 192#64 = _
    rw [stack55, frameOffset]
    rfl
  have number : s57.registers .a7 = 207#64 := by
    rw [e57.registers]
    change s56.registers .zero + 207#64 = _
    rw [(Option.some.inj (e56.reached.regs .zero)).symm, BitVec.zero_add]
  have raw (g : GPR) := readGPR_known e57.reached.regs g
  refine ⟨s57, e57.reached, args, (raw .a7).trans number, (raw .a0).trans fd,
    (raw .a1).trans buf, (raw .a2).trans cap, (raw .a3).trans flags, (raw .a4).trans source,
    (raw .a5).trans length, ?_, saved, ?_, ?_⟩
  · change mappedBytes (memoryView place s57.machine) (readGPR s57.machine (r 15)) 4 = _
    have rawLength : readGPR s57.machine (r 15) = senderLengthPointer initial := (raw .a5).trans length
    rw [rawLength, ← lengthBytes]
    apply bytesViewSame
    intro i _
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    unfold senderLengthPointer
    rw [tailMem]
    rfl
  · rw [e57.trace, e56.trace, e55.trace, e54.trace, e53.trace, e52.trace, e51.trace,
      e50.trace, e49.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    change s48.trace.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ s48.trace.length + 9
    omega
  · rw [e57.effects, e56.effects, e55.effects, e54.effects, e53.effects, e52.effects,
      e51.effects, e50.effects, e49.effects]

theorem ReceiveReady.loan {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before state : RunState}
    (entry : Entry place table socket deadline initial)
    (ready : ReceiveReady place initial original socket before state) :
    receiveLoan place initial (receiveCall place state.machine) := by
  unfold receiveLoan
  rw [ready.buffer, ready.sender, ready.length]
  refine ⟨?_, writeFrameLoan entry (offset := 80) (by decide), readFrameLoan entry (offset := 208) (by decide),
    writeFrameLoan entry (offset := 208) (by decide), rfl⟩
  intro i hi
  have valid := entry.valid (eventStorage initial) (by simp [writableRegions])
  have inEvent := region_span valid (offset := 56)
    (show 56 + packetCapacity ≤ (eventStorage initial).size from by change 56 + packetCapacity ≤ eventCapacity; decide) i hi
  have access : inRegions (writableRegions initial) _ := ⟨eventStorage initial, by simp [writableRegions], inEvent⟩
  exact ⟨access, entry.write _ access, entry.ordinaryBacking _ ⟨eventStorage initial, by simp [writableRegions], inEvent⟩⟩

theorem ReceiveReady.savedAfter {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before state after : RunState}
    (entry : Entry place table socket deadline initial)
    (ready : ReceiveReady place initial original socket before state)
    (reply : ReceiveCompletion)
    (memory : after.machine.mem = receiveMemory place state.machine reply) :
    SavedFrame place initial after.machine original := by
  intro i
  apply (ready.saved i).transfer
  intro k hk
  rw [memory]
  apply receiveOutside
  intro address permit alias
  have limit := i.isLt
  have savedFits : (16 + 8 * i.val) + 8 ≤ 240 := by omega
  have savedSpan := frameSpan entry savedFits k hk
  have savedIn : inRegions (writableRegions initial) _ := ⟨frame initial, by simp [writableRegions], savedSpan⟩
  have disjoint (off width j : Nat) (fits : off + width ≤ 240) (high : 72 ≤ off) (hj : j < width) :
      place.backing ((frame initial).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) ≠
      place.backing ((frame initial).base + BitVec.ofNat 64 (16 + 8 * i.val) + BitVec.ofNat 64 k) := by
    apply entry.scratchAliases
    · exact ⟨frame initial, by simp [writableRegions], frameSpan entry fits j hj⟩
    · exact savedIn
    · exact frameApart fits savedFits (.inr (by omega)) hj hk
  rcases permit with payload | sender | length
  · obtain ⟨j, hj, eq⟩ := payload
    have span := region_span (entry.valid (eventStorage initial) (by simp [writableRegions])) (offset := 56)
      (width := packetCapacity) (show 56 + packetCapacity ≤ (eventStorage initial).size from by change 56 + packetCapacity ≤ eventCapacity; decide) j hj
    rw [ready.buffer] at eq
    have inside : (eventStorage initial).Contains address := by
      rw [eq]
      exact span
    have different : address ≠ (frame initial).base + BitVec.ofNat 64 (16 + 8 * i.val) + BitVec.ofNat 64 k :=
      fun same => entry.distinctScratch _ savedSpan (same ▸ inside)
    exact entry.scratchAliases _ _ ⟨eventStorage initial, by simp [writableRegions], inside⟩ savedIn different alias
  · obtain ⟨j, hj, eq⟩ := sender
    rw [ready.sender] at eq
    exact disjoint 80 128 j (by decide) (by decide) hj (eq ▸ alias)
  · obtain ⟨j, hj, eq⟩ := length
    rw [ready.length] at eq
    exact disjoint 208 4 j (by decide) (by decide) hj (eq ▸ alias)

structure ReceiveExit (place : Placement) (initial : Machine) (original : Registers)
    (trap : Machine) (before : RunState) (reply : ReceiveCompletion) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 58)
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  value : state.registers .a0 = rawReceive reply
  memory : state.machine.mem = receiveMemory place trap reply
  traceBound : state.trace.length ≤ before.trace.length + 10
  effects : state.effects = before.effects ++ [.receive (receiveCall place trap) reply]

theorem receiveExit {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {before state : RunState} (entry : Entry place table socket deadline initial)
    (ready : ReceiveReady place initial original socket before state) (reply : ReceiveCompletion) :
    ∃ next, ReceiveExit place initial original state.machine before reply next := by
  obtain ⟨next, resumed, regs, memory, trace, effects⟩ :=
    receiveStep entry ready.reached (ready.loan entry) ready.number ready.flags reply
  refine ⟨next, resumed, ?_, ready.savedAfter entry reply memory, ?_, memory, ?_, ?_⟩
  · rw [regs]
    exact argsOfUnchanged ready.arguments rfl rfl rfl rfl
  · rw [regs]
    rfl
  · rw [trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have b := ready.traceBound
    omega
  · rw [effects, ready.effects]

end Discv5.ShellReceive.RISCV64.Linux
