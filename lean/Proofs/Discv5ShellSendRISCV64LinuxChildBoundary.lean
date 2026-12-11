import Proofs.Discv5ShellSendRISCV64LinuxChildGeometry
import Proofs.Discv5ShellSendRISCV64LinuxRun

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)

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

structure Handoff (initial : Machine) (socket : Socket) (regs : Registers) : Prop where
  sp : regs .stack = (frame initial).base
  ra : regs .ra = childReturn (pc initial)
  endpoint : regs .a0 = endpointAddress initial
  socketFamily : regs .a1 = socket.family.toBitVec
  output : regs .a2 = sockaddrAddress initial

private theorem beforeChildStable {place : Placement} {initial start current : Machine}
    (caller : RuntimeStable place initial start)
    (child : ChildStable (childPlacement place start) (childBase (pc initial))
      (endpointAddress initial) start current) :
    RuntimeStable place initial current :=
  ⟨(child.1.registers .cur_privilege rfl).trans caller.1,
    child.1.tags.trans caller.2.1, caller.2.2.trans child.2.1⟩

private theorem childLeaseBytes {place : Placement} {initial start current : Machine}
    {a : Address} {width : Nat}
    (stable : ChildStable (childPlacement place start) (childBase (pc initial))
      (endpointAddress initial) start current)
    (leased : ∀ i < width, Discv5.ShellSockaddr.RISCV64.Linux.leased
      (endpointAddress initial) (childBase (pc initial)) (a + BitVec.ofNat 64 i)) :
    mappedBytes (currentView place current) a width = mappedBytes (currentView place start) a width := by
  apply bytesViewSame
  intro i hi
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (stable.2.2 _ (leased i hi))

theorem childBoundary {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial start : Machine} (entry : Entry place table socket (.send endpoint payload) initial)
    (frame : Kept place initial initial start) :
    ChildBoundary (childPlacement place start) (childBase (pc initial))
      (endpointAddress initial) (sockaddrAddress initial) start := by
  let action := Action.send endpoint payload
  have inCode (a : Address) (hit : (ChildCode (childBase (pc initial))).Contains a) :
      Executable initial a := .inr hit
  have inData (a : Address) (hit : (ChildInput (endpointAddress initial)).Contains a) :
      Readable initial action a :=
    ⟨actionStorage initial action, by simp, (endpointRegion entry).2 _ hit⟩
  have inOutput (a : Address) (hit : (ChildOutput (sockaddrAddress initial)).Contains a) :
      Writable initial a :=
    ⟨Linux.frame initial, by simp [scratch], (sockaddrRegion entry).2 _ hit⟩
  have caller := frame.runtime entry
  refine {
    user := caller.1.trans entry.user
    profile := fun s stable => entry.extensions s (beforeChildStable caller stable)
    fetchRAM := ?_
    dataRAM := ?_
    storeRAM := ?_
    fetchContiguous := entry.childTextContiguous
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
    simp only [childPlacement]
    rw [← childLeaseBytes stable (fun i hi => .inl (hit i hi))]
    exact ram.2
  · intro s stable a w width aligned hit
    have ram := entry.loadRAM s (beforeChildStable caller stable) a w width aligned
      (fun i hi => inData _ (hit i hi))
    refine ⟨ram.1, ?_⟩
    simp only [childPlacement]
    rw [← childLeaseBytes stable (fun i hi => .inr (hit i hi))]
    exact ram.2
  · intro s stable a w width aligned hit
    exact entry.storeRAM s (beforeChildStable caller stable) a w width aligned
      (fun i hi => inOutput _ (hit i hi))
  · intro a width scalar aligned hit
    have which : width = 2 ∨ width = 4 ∨ width = 8 :=
      scalar.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h))
    exact entry.granuleContiguous a width which aligned (fun i hi => .inr (.inl (inData _ (hit i hi))))
  · intro a width scalar aligned hit
    exact entry.granuleContiguous a width scalar aligned (fun i hi => .inr (.inr (inOutput _ (hit i hi))))
  · intro a h
    rcases h with (codeHit | dataHit) | outputHit
    · exact entry.ordinaryBacking a (.inr (.inr (inCode _ codeHit)))
    · exact entry.ordinaryBacking a (.inr (.inl (inData _ dataHit)))
    · exact entry.ordinaryBacking a (.inl (inOutput _ outputHit))
  · intro a b aHit bHit distinct
    rcases bHit with (codeHit | dataHit) | outputHit
    · intro same
      apply entry.stableAliases (childCode initial) (by simp [immutable]) (place.backing b) ⟨b, codeHit, rfl⟩
      obtain ⟨r, member, hit⟩ := inOutput a aHit
      exact ⟨r, member, a, hit, same⟩
    · intro same
      apply entry.stableAliases (actionStorage initial action) (by simp [immutable, action])
        (place.backing b) ⟨b, (endpointRegion entry).2 b dataHit, rfl⟩
      obtain ⟨r, member, hit⟩ := inOutput a aHit
      exact ⟨r, member, a, hit, same⟩
    · exact entry.scratchAliases a b (inOutput a aHit) (inOutput b outputHit) distinct
  · intro a inputHit outHit
    have write : WritableByte place initial (place.backing a) := by
      obtain ⟨r, member, hit⟩ := inOutput a outHit
      exact ⟨r, member, a, hit, rfl⟩
    rcases inputHit with text | data
    · exact entry.stableAliases (childCode initial) (by simp [immutable]) _
        ⟨a, text, rfl⟩ write
    · exact entry.stableAliases (actionStorage initial action) (by simp [immutable, action]) _
        ⟨a, (endpointRegion entry).2 a data, rfl⟩ write
  · intro s stable a hit
    exact entry.dataUnmasked s (beforeChildStable caller stable) a (inData _ hit)

end Discv5.ShellSend.RISCV64.Linux
