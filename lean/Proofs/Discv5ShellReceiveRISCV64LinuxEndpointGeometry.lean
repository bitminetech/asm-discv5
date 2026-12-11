import Proofs.Discv5ShellEndpointLinuxRISCV64Scalar
import Proofs.Discv5ShellReceiveRISCV64LinuxRecv

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

set_option maxRecDepth 14000

local notation "EC" => Discv5.ShellEndpoint.LinuxRISCV64.code
local notation "EI" => Discv5.ShellEndpoint.LinuxRISCV64.input
local notation "EO" => Discv5.ShellEndpoint.LinuxRISCV64.output
local notation "EL" => Discv5.ShellEndpoint.LinuxRISCV64.leased
local notation "ES" => Discv5.ShellEndpoint.LinuxRISCV64.Stable
local notation "EB" => Discv5.ShellEndpoint.LinuxRISCV64.LinuxBoundary
local notation "EE" => Discv5.ShellEndpoint.LinuxRISCV64.Entry

def endpointPointer (initial : Machine) : Address := (eventStorage initial).base + 16#64

private theorem inSubregion {outer : Region} {offset width : Nat} {a : Address}
    (valid : outer.Valid) (fits : offset + width ≤ outer.size)
    (inside : (⟨outer.base + BitVec.ofNat 64 offset, width⟩ : Region).Contains a) :
    outer.Contains a := by
  have bound : outer.base.toNat + outer.size ≤ 2^64 := valid
  change (outer.base + BitVec.ofNat 64 offset).toNat ≤ a.toNat ∧
    a.toNat < (outer.base + BitVec.ofNat 64 offset).toNat + width at inside
  have positive : 0 < width := by omega
  change outer.base.toNat ≤ a.toNat ∧ a.toNat < outer.base.toNat + outer.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
    Nat.mod_eq_of_lt (by omega : outer.base.toNat + offset < 2^64)] at inside
  omega

theorem senderInside {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    {a : Address} (inside : (EI (senderPointer initial)).Contains a) : (frame initial).Contains a :=
  inSubregion (offset := 80) (width := 24) (entry.valid _ (by simp [writableRegions]))
    (show 80 + 24 ≤ (frame initial).size from by change 104 ≤ 240; decide) inside

theorem endpointInside {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    {a : Address} (inside : (EO (endpointPointer initial)).Contains a) : (eventStorage initial).Contains a :=
  inSubregion (offset := 16) (width := 32) (entry.valid _ (by simp [writableRegions]))
    (show 16 + 32 ≤ (eventStorage initial).size from by change 48 ≤ eventCapacity; decide) inside

theorem senderRead {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    {a : Address} (inside : (EI (senderPointer initial)).Contains a) :
    inRegions (readableRegions initial) a :=
  ⟨frame initial, by simp [readableRegions], senderInside entry inside⟩

theorem senderWrite {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    {a : Address} (inside : (EI (senderPointer initial)).Contains a) :
    inRegions (writableRegions initial) a :=
  ⟨frame initial, by simp [writableRegions], senderInside entry inside⟩

theorem endpointWrite {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    {a : Address} (inside : (EO (endpointPointer initial)).Contains a) :
    inRegions (writableRegions initial) a :=
  ⟨eventStorage initial, by simp [writableRegions], endpointInside entry inside⟩

theorem endpointExecute {initial : Machine} {a : Address}
    (inside : (EC (endpointBase (pc initial))).Contains a) :
    inRegions (executableRegions initial) a :=
  ⟨endpointCode initial, by simp [executableRegions], inside⟩

theorem endpointStableCode {initial : Machine} {a : Address}
    (inside : (EC (endpointBase (pc initial))).Contains a) : inRegions (stableRegions initial) a :=
  ⟨endpointCode initial, by simp [stableRegions, executableRegions], inside⟩

theorem endpointRuntime {place : Placement} {initial s t : Machine}
    (outer : RuntimeStable place initial s)
    (inner : ES (endpointPlacement place s) (endpointBase (pc initial)) (senderPointer initial) s t) :
    RuntimeStable place initial t :=
  ⟨(inner.1.registers .cur_privilege rfl).trans outer.1, inner.1.tags.trans outer.2.1,
    outer.2.2.trans inner.2.1⟩

theorem mappedChildren {place : Placement} {s t : Machine} {address : Address} {width : Nat}
    (agree : ∀ i < width, t.mem[(place.backing (address + BitVec.ofNat 64 i)).toNat]? =
      s.mem[(place.backing (address + BitVec.ofNat 64 i)).toNat]?) :
    mappedBytes (memoryView place t) address width = mappedBytes (memoryView place s) address width := by
  apply Discv5.ShellSend.RISCV64.Linux.bytesViewSame
  intro i hi
  exact congrArg (fun v => Option.getD v 0) (agree i hi)

theorem endpointBoundary {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial s : Machine} (entry : Entry place table socket deadline initial)
    (outer : Frame place initial s) :
    EB (endpointPlacement place s) (endpointBase (pc initial)) (senderPointer initial) (endpointPointer initial) s := by
  refine {
    user := outer.1.1.trans entry.user
    profile := fun t stable => let profile := entry.extensions t (endpointRuntime outer.1 stable); ⟨profile.1, profile.2.1⟩
    fetchRAM := ?_,
    dataRAM := ?_,
    storeRAM := ?_,
    fetchContiguous := ?_,
    dataContiguous := ?_,
    storeContiguous := ?_,
    ordinaryBacking := ?_,
    noAlias := ?_,
    protectedSeparate := ?_,
    unmasked := fun t stable a inside => entry.dataUnmasked t (endpointRuntime outer.1 stable) a (senderRead entry inside)
    dataProfile := fun t stable => entry.dataProfile t (endpointRuntime outer.1 stable)
    executeGrant := fun a inside => entry.exec a (endpointExecute inside)
    readGrant := fun a inside => entry.read a (senderRead entry inside)
    writeGrant := fun a inside => entry.write a (endpointWrite entry inside) }
  · intro t stable a w widths span
    have actual := entry.fetchRAM t (endpointRuntime outer.1 stable) a w widths
      (fun i hi => endpointExecute (span i hi))
    have same := mappedChildren (place := place) (width := w) (fun i hi => stable.2.2 _ (Or.inl (span i hi)))
    exact ⟨actual.1, same ▸ actual.2⟩
  · intro t stable a w widths aligned span
    have ww : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := Or.inr widths
    have actual := entry.loadRAM t (endpointRuntime outer.1 stable) a w ww aligned
      (fun i hi => senderRead entry (span i hi))
    have same := mappedChildren (place := place) (width := w) (fun i hi => stable.2.2 _ (Or.inr (span i hi)))
    exact ⟨actual.1, same ▸ actual.2⟩
  · intro t stable a w widths aligned span
    exact entry.storeRAM t (endpointRuntime outer.1 stable) a w (Or.inr (Or.inr widths)) aligned
      (fun i hi => endpointWrite entry (span i hi))
  · intro a w widths span
    have small : w ≤ 4 := by rcases widths with rfl | rfl <;> decide
    exact entry.contiguous a w (by rcases widths with rfl | rfl <;> simp) (.inr (.inl ⟨small, span⟩))
  · intro a w widths aligned span
    exact entry.contiguous a w (Or.inr widths)
      (.inr (.inr ⟨aligned, fun i hi => ⟨frame initial, by simp [writableRegions], senderInside entry (span i hi)⟩⟩))
  · intro a w widths aligned span
    exact entry.contiguous a w (Or.inr (Or.inr widths))
      (.inr (.inr ⟨aligned, fun i hi =>
        ⟨eventStorage initial, by simp [writableRegions], endpointInside entry (span i hi)⟩⟩))
  · intro a grant
    rcases grant with (code | sender) | output
    · exact entry.ordinaryBacking _ ⟨endpointCode initial, by simp [executableRegions], code⟩
    · exact entry.ordinaryBacking _ ⟨frame initial, by simp [writableRegions], senderInside entry sender⟩
    · exact entry.ordinaryBacking _ ⟨eventStorage initial, by simp [writableRegions], endpointInside entry output⟩
  · intro a b output grant distinct
    rcases grant with (code | sender) | other
    · intro alias
      exact entry.stableAliases b (endpointStableCode code) ⟨a, endpointWrite entry output, alias⟩
    · exact entry.scratchAliases a b (endpointWrite entry output) (senderWrite entry sender) distinct
    · exact entry.scratchAliases a b (endpointWrite entry output) (endpointWrite entry other) distinct
  · intro a grant output
    rcases grant with code | sender
    · exact entry.stableAliases a (endpointStableCode code) ⟨a, endpointWrite entry output, rfl⟩
    · exact entry.distinctScratch a (senderInside entry sender) (endpointInside entry output)

private def endpointRegister : Discv5.ShellEndpoint.LinuxRISCV64.GPR → GPR
  | .zero => .zero | .ra => .ra | .t0 => .t0 | .t1 => .t1 | .t2 => .t2
  | .t3 => .t3 | .t4 => .t4 | .a0 => .a0 | .a1 => .a1

theorem endpointBaseAligned {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial) :
    (endpointBase (pc initial)).toNat % 4 = 0 := by
  change (pc initial - 720#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show 720#64 ≤ pc initial from entry.baseLower)]
  have aligned := entry.codeAlignment
  change ((pc initial).toNat - 720) % 4 = 0
  omega

private theorem subregionValid {outer : Region} {offset width : Nat}
    (valid : outer.Valid) (fits : offset + width ≤ outer.size) :
    (⟨outer.base + BitVec.ofNat 64 offset, width⟩ : Region).Valid := by
  have bound : outer.base.toNat + outer.size ≤ 2^64 := valid
  change (outer.base + BitVec.ofNat 64 offset).toNat + width ≤ 2^64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have off : offset % 2^64 ≤ offset := Nat.mod_le _ _
  have widened := Nat.mod_le (outer.base.toNat + offset % 2^64) (2^64)
  omega

theorem endpointEntry {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {state : RunState} (entry : Entry place table socket deadline initial)
    (reached : Reached place initial state (endpointBase (pc initial)))
    (arguments : Arguments initial state.registers)
    (source : state.registers .a0 = senderPointer initial)
    (target : state.registers .a1 = endpointPointer initial)
    (returnPC : link state.machine = sitePC (pc initial) 65) :
    EE (endpointPlacement place state.machine) state.machine := by
  have pcEq : pc state.machine = endpointBase (pc initial) := by
    simp [pc, reached.address]
  have src : Discv5.ShellEndpoint.LinuxRISCV64.source state.machine = senderPointer initial := by
    have known := reached.regs .a0
    change state.machine.regs.get? .x10 = _ at known
    simp [Discv5.ShellEndpoint.LinuxRISCV64.source, known, source]
  have dst : Discv5.ShellEndpoint.LinuxRISCV64.destination state.machine = endpointPointer initial := by
    have known := reached.regs .a1
    change state.machine.regs.get? .x11 = _ at known
    simp [Discv5.ShellEndpoint.LinuxRISCV64.destination, known, target]
  have stack : state.machine.regs.get? .x2 = some (wrapperStack initial) := by
    have known := reached.regs .stack
    change state.machine.regs.get? .x2 = _ at known
    rw [known, arguments.stack]
  have returnAddress : link state.machine = pc initial + 184#64 := returnPC
  have returnIn : (code initial).Contains (link state.machine) := by
    rw [returnAddress]
    have valid := entry.valid (code initial) (by simp [stableRegions, executableRegions])
    have span := region_span valid (offset := 184) (width := 2)
      (show 184 + 2 ≤ (code initial).size from by change 186 ≤ executableExtent; decide) 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at span
    exact span
  refine {
    boundary := ?_,
    image := ?_,
    width := ?_,
    alignment := ?_,
    inputExtent := ?_,
    outputExtent := ?_,
    inputAlignment := ?_,
    outputAlignment := ?_,
    sp := ⟨wrapperStack initial, stack, (wrapperStackProperties entry).2⟩,
    initialPC := by change state.machine.regs.get? .PC = some (pc state.machine); rw [pcEq]; exact reached.address,
    fullRegs := ⟨state.registers ∘ endpointRegister, fun g => by
      have identity : g.read state.machine = (endpointRegister g).read state.machine := by cases g <;> rfl
      change g.read state.machine = some (state.registers (endpointRegister g))
      rw [identity]
      exact reached.regs (endpointRegister g)⟩,
    returnAligned := ?_,
    returnOutside := ?_,
    returnExecutable := entry.exec _ ⟨code initial, by simp [executableRegions], returnIn⟩ }
  · rw [show Discv5.ShellEndpoint.LinuxRISCV64.pc state.machine = pc state.machine from rfl, pcEq, src, dst]
    exact endpointBoundary entry ⟨reached.frame.runtime entry, reached.frame.memory⟩
  · intro i hi
    change (memoryView place state.machine).byteAt (pc state.machine + BitVec.ofNat 64 i) = _
    rw [pcEq]
    have valid := entry.valid (endpointCode initial) (by simp [stableRegions, executableRegions])
    have small : i < (endpointCode initial).size := by
      change i < 140
      exact Nat.lt_of_lt_of_le hi (by decide +kernel)
    have span := region_span valid (offset := 0) (width := (endpointCode initial).size) (by simp) i small
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at span
    have same := reached.frame.memory _ (entry.stableAliases _ (endpointStableCode span))
    change state.machine.mem[(place.backing (endpointBase (pc initial) + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    change state.machine.mem[(place.backing (endpointBase (pc initial) + BitVec.ofNat 64 i)).toNat]? =
      initial.mem[(place.backing (endpointBase (pc initial) + BitVec.ofNat 64 i)).toNat]? at same
    rw [same]
    exact entry.endpointImage i hi
  · rw [show Discv5.ShellEndpoint.LinuxRISCV64.pc state.machine = pc state.machine from rfl, pcEq]
    exact entry.valid (endpointCode initial) (by simp [stableRegions, executableRegions])
  · rw [show Discv5.ShellEndpoint.LinuxRISCV64.pc state.machine = pc state.machine from rfl, pcEq]
    exact endpointBaseAligned entry
  · rw [src]
    exact subregionValid (offset := 80) (width := 24) (entry.valid (frame initial) (by simp [writableRegions]))
      (show 80 + 24 ≤ (frame initial).size from by change 104 ≤ 240; decide)
  · rw [dst]
    exact subregionValid (offset := 16) (width := 32) (entry.valid (eventStorage initial) (by simp [writableRegions]))
      (show 16 + 32 ≤ (eventStorage initial).size from by change 48 ≤ eventCapacity; decide)
  · rw [src]
    exact alignedOffset (entry.valid (frame initial) (by simp [writableRegions])) (by decide)
      (offset := 80) (width := 8) (show 80 + 8 ≤ (frame initial).size from by change 88 ≤ 240; decide)
      (by have h := frameAligned entry; omega) (by decide)
  · rw [dst]
    exact alignedOffset (entry.valid (eventStorage initial) (by simp [writableRegions])) (by decide)
      (offset := 16) (width := 8) (show 16 + 8 ≤ (eventStorage initial).size from by change 24 ≤ eventCapacity; decide)
      (entry.loanAlignment _ (by simp)) (by decide)
  · change Sail.BitVec.access (link state.machine) 0 = 0#1
    rw [returnAddress]
    exact codeEven _ entry.codeAlignment 184 (by decide)
  · change ¬(EC (pc state.machine)).Contains (link state.machine)
    rw [pcEq, returnAddress]
    intro impossible
    have lower : 720#64 ≤ pc initial := entry.baseLower
    have codeFits : (code initial).base.toNat + (code initial).size ≤ 2^64 :=
      entry.valid (code initial) (by simp [stableRegions, executableRegions])
    change (pc initial).toNat + 276 ≤ 2^64 at codeFits
    have ending := impossible.2
    change (pc initial + 184#64).toNat < (pc initial - 720#64).toNat + 140 at ending
    rw [BitVec.toNat_sub_of_le lower, BitVec.toNat_add] at ending
    change ((pc initial).toNat + 184) % 2^64 < (pc initial).toNat - 720 + 140 at ending
    rw [Nat.mod_eq_of_lt (by omega)] at ending
    omega

theorem endpointArgRegs {place : Discv5.ShellEndpoint.LinuxRISCV64.Placement} {s : Machine}
    (entry : Discv5.ShellEndpoint.LinuxRISCV64.Entry place s) :
    readGPR s (r 10) = Discv5.ShellEndpoint.LinuxRISCV64.source s ∧
      readGPR s (r 11) = Discv5.ShellEndpoint.LinuxRISCV64.destination s := by
  obtain ⟨rf, good⟩ := entry.fullRegs
  have src := good .a0
  have dst := good .a1
  change s.regs.get? .x10 = some (rf .a0) at src
  change s.regs.get? .x11 = some (rf .a1) at dst
  have readSrc : (rX_bits (r 10)).run s = .ok (rf .a0) s :=
    Discv5.ShellEndpoint.LinuxRISCV64.GPR.run_read s .a0 _ src
  have readDst : (rX_bits (r 11)).run s = .ok (rf .a1) s :=
    Discv5.ShellEndpoint.LinuxRISCV64.GPR.run_read s .a1 _ dst
  simp only [readGPR, readSrc, readDst, Discv5.ShellEndpoint.LinuxRISCV64.source,
    Discv5.ShellEndpoint.LinuxRISCV64.destination, src, dst, Option.getD_some, and_self]

end Discv5.ShellReceive.RISCV64.Linux
