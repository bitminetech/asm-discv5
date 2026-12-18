import Proofs.Discv5ShellOpenRISCV64LinuxDual

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

open Discv5.ShellSend.RISCV64.Linux (bytesViewSame)

local notation "ChildEntry" => Discv5.ShellSockaddr.RISCV64.Linux.Entry
local notation "ChildBoundary" => Discv5.ShellSockaddr.RISCV64.Linux.LinuxBoundary
local notation "ChildStable" => Discv5.ShellSockaddr.RISCV64.Linux.Stable
local notation "ChildGPR" => Discv5.ShellSockaddr.RISCV64.Linux.GPR
local notation "ChildCode" => Discv5.ShellSockaddr.RISCV64.Linux.code
local notation "ChildInput" => Discv5.ShellSockaddr.RISCV64.Linux.input
local notation "ChildOutput" => Discv5.ShellSockaddr.RISCV64.Linux.output

def callerRegister : ChildGPR → GPR
  | .zero => .zero
  | .ra => .ra
  | .t0 => .t0
  | .t1 => .t1
  | .t2 => .t2
  | .t3 => .t3
  | .a0 => .a0
  | .a1 => .a1
  | .a2 => .a2

theorem subregion {region : Region} (valid : region.Valid) {offset size : Nat}
    (positive : 0 < size) (fit : offset + size ≤ region.size) :
    let child : Region := ⟨region.base + BitVec.ofNat 64 offset, size⟩
    child.Valid ∧ ∀ a, child.Contains a → region.Contains a := by
  have bounds : region.base.toNat + region.size ≤ 2^64 := valid
  have base : (region.base + BitVec.ofNat 64 offset).toNat = region.base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show region.base.toNat + offset < 2^64 by omega)]
  refine ⟨?_, ?_⟩
  · change (region.base + BitVec.ofNat 64 offset).toNat + size ≤ 2^64
    omega
  · intro a inside
    change (region.base + BitVec.ofNat 64 offset).toNat ≤ a.toNat ∧
      a.toNat < (region.base + BitVec.ofNat 64 offset).toNat + size at inside
    change region.base.toNat ≤ a.toNat ∧ a.toNat < region.base.toNat + region.size
    omega

def endpointAddress (s : Machine) := (input s).base
def sockaddrAddress (s : Machine) := (scratch s).address
def childReturn (a : Address) : Address := a + 164

theorem sockaddrRegion {place : Placement} {ep : UDPEndpoint} {s : Machine} (e : Entry place ep s) :
    (ChildOutput (sockaddrAddress s)).Valid ∧
    ∀ a, (ChildOutput (sockaddrAddress s)).Contains a → (frame s).Contains a :=
  subregion (e.valid (frame s) (by simp [writableRegions])) (offset := 64) (size := 32)
    (by decide) (by change 64 + 32 ≤ 208; decide)

theorem childTextAligned {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial) :
    (sockaddrBase (pc initial)).toNat % 4 = 0 := by
  have lower : (432 : Address) ≤ pc initial := entry.baseLower
  have aligned := entry.codeAlignment
  unfold sockaddrBase
  rw [BitVec.toNat_sub_of_le lower]
  change ((pc initial).toNat - 432) % 4 = 0
  omega

theorem childReturnValid {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial) :
    (code initial).Contains (childReturn (pc initial)) ∧
    ¬(sockaddrCode initial).Contains (childReturn (pc initial)) := by
  have callerValid := entry.valid (code initial) (by simp [stableRegions, executableRegions])
  have lower : (432 : Address) ≤ pc initial := entry.baseLower
  have size : (pc initial).toNat + 276 ≤ 2^64 := callerValid
  have lowerNat := entry.baseLower
  have address : (childReturn (pc initial)).toNat = (pc initial).toNat + 164 := by
    unfold childReturn
    rw [BitVec.toNat_add]
    change ((pc initial).toNat + 164) % 2^64 = (pc initial).toNat + 164
    exact Nat.mod_eq_of_lt (by omega)
  have childAddress : (sockaddrBase (pc initial)).toNat = (pc initial).toNat - 432 := by
    unfold sockaddrBase
    rw [BitVec.toNat_sub_of_le lower]
    rfl
  refine ⟨offset_in_region callerValid (i := 164) (show 164 < 276 by decide), ?_⟩
  intro inside
  change (sockaddrBase (pc initial)).toNat ≤ (childReturn (pc initial)).toNat ∧
    (childReturn (pc initial)).toNat < (sockaddrBase (pc initial)).toNat + 144 at inside
  omega

private theorem beforeChildStable {place : Placement} {initial start current : Machine}
    (caller : RuntimeStable place initial start)
    (child : ChildStable (sockaddrPlacement place start) (sockaddrBase (pc initial))
      (endpointAddress initial) start current) :
    RuntimeStable place initial current :=
  ⟨(child.1.registers .cur_privilege rfl).trans caller.1,
    child.1.tags.trans caller.2.1, caller.2.2.trans child.2.1⟩

private theorem childLeaseBytes {place : Placement} {initial start current : Machine}
    {a : Address} {width : Nat}
    (stable : ChildStable (sockaddrPlacement place start) (sockaddrBase (pc initial))
      (endpointAddress initial) start current)
    (leased : ∀ i < width, Discv5.ShellSockaddr.RISCV64.Linux.leased
      (endpointAddress initial) (sockaddrBase (pc initial)) (a + BitVec.ofNat 64 i)) :
    mappedBytes (memoryView place current) a width = mappedBytes (memoryView place start) a width := by
  apply bytesViewSame
  intro i hi
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (stable.2.2 _ (leased i hi))

theorem childBoundary {place : Placement} {ep : UDPEndpoint} {initial start : Machine}
    (entry : Entry place ep initial) (frame : Kept place initial initial start) :
    ChildBoundary (sockaddrPlacement place start) (sockaddrBase (pc initial))
      (endpointAddress initial) (sockaddrAddress initial) start := by
  have inCode (a : Address) (hit : (ChildCode (sockaddrBase (pc initial))).Contains a) :
      inRegions (executableRegions initial) a := ⟨sockaddrCode initial, by simp [executableRegions], hit⟩
  have inData (a : Address) (hit : (ChildInput (endpointAddress initial)).Contains a) :
      inRegions (readableRegions initial) a := ⟨input initial, by simp [readableRegions], hit⟩
  have inOutput (a : Address) (hit : (ChildOutput (sockaddrAddress initial)).Contains a) :
      inRegions (writableRegions initial) a :=
    ⟨Linux.frame initial, by simp [writableRegions], (sockaddrRegion entry).2 _ hit⟩
  have lease (a : Address) (hit : Discv5.ShellSockaddr.RISCV64.Linux.leased
      (endpointAddress initial) (sockaddrBase (pc initial)) a) :
      inRegions (stableRegions initial) a := by
    rcases hit with text | data
    · exact ⟨sockaddrCode initial, by simp [stableRegions, executableRegions], text⟩
    · exact ⟨input initial, by simp [stableRegions], data⟩
  have caller := frame.runtime entry
  refine {
    user := caller.1.trans entry.user
    profile := fun s stable => by
      have ext := entry.extensions s (beforeChildStable caller stable)
      exact ⟨ext.1, ext.2.1⟩
    fetchRAM := ?_
    dataRAM := ?_
    storeRAM := ?_
    fetchContiguous := fun a w width hit => entry.contiguous a w (by rcases width with rfl | rfl <;> simp)
      (.inl ⟨by rcases width with rfl | rfl <;> decide, hit⟩)
    dataContiguous := ?_
    storeContiguous := ?_
    ordinaryBacking := ?_
    noAlias := ?_
    protectedSeparate := ?_
    unmasked := ?_
    dataProfile := fun s stable => entry.dataProfile s (beforeChildStable caller stable)
    executeGrant := fun a hits => entry.exec a (inCode a hits)
    readGrant := fun a hits => entry.read a (inData a hits)
    writeGrant := fun a hits => entry.write a (inOutput a hits) }
  · intro s stable a w width hit
    have ram := entry.fetchRAM s (beforeChildStable caller stable) a w width
      (fun i hi => inCode _ (hit i hi))
    refine ⟨ram.1, ?_⟩
    simp only [sockaddrPlacement]
    rw [← childLeaseBytes stable (fun i hi => .inl (hit i hi))]
    exact ram.2
  · intro s stable a w width aligned hit
    have ram := entry.loadRAM s (beforeChildStable caller stable) a w (.inr (.inr width)) aligned
      (fun i hi => inData _ (hit i hi))
    refine ⟨ram.1, ?_⟩
    simp only [sockaddrPlacement]
    rw [← childLeaseBytes stable (fun i hi => .inr (hit i hi))]
    exact ram.2
  · intro s stable a w width aligned hit
    exact entry.storeRAM s (beforeChildStable caller stable) a w (.inr width) aligned
      (fun i hi => inOutput _ (hit i hi))
  · intro a width scalar aligned hit
    apply entry.contiguous _ _ (.inr (.inr scalar)) (.inr (.inr ⟨aligned, ?_⟩))
    intro i hi
    obtain ⟨r, mem, inside⟩ := inData _ (hit i hi)
    exact ⟨r, by simp [mem], inside⟩
  · intro a width scalar aligned hit
    apply entry.contiguous _ _ (.inr scalar) (.inr (.inr ⟨aligned, ?_⟩))
    intro i hi
    obtain ⟨r, mem, inside⟩ := inOutput _ (hit i hi)
    exact ⟨r, by simp [mem], inside⟩
  · intro a h
    apply entry.ordinaryBacking
    rcases h with (text | data) | out
    · exact ⟨sockaddrCode initial, by simp [executableRegions], text⟩
    · exact ⟨input initial, by simp [readableRegions], data⟩
    · exact ⟨Linux.frame initial, by simp [writableRegions], (sockaddrRegion entry).2 _ out⟩
  · intro a b output protectedByte distinct
    rcases protectedByte with stable | scratchByte
    · exact fun same => entry.stableAliases b (lease b stable) ⟨a, inOutput a output, same⟩
    · exact entry.scratchAliases _ _ (inOutput a output) (inOutput b scratchByte) distinct
  · intro a stable out
    exact entry.stableAliases _ (lease a stable) ⟨a, inOutput a out, rfl⟩
  · intro s stable a hit
    exact entry.dataUnmasked s (beforeChildStable caller stable) a (inData _ hit)

end Discv5.ShellOpen.RISCV64.Linux
