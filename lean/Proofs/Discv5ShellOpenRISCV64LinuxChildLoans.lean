import Proofs.Discv5ShellOpenRISCV64LinuxChildRegisters
import Proofs.Discv5ShellOpenRISCV64LinuxChildCall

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

open Discv5.ShellSockaddr.RISCV64.Linux (Encoded Encodes fields)
open Discv5.ShellReceive.RISCV64.Linux (Outside)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

theorem localWrite (e : Entry place ep s) (off width : Nat) (fits : off + width ≤ 208) :
    writeLoan place s (localBase s + BitVec.ofNat 64 off) width := by
  intro i hi
  have h := region_span (e.valid (frame s) (by simp [writableRegions])) fits i hi
  have loan : inRegions (writableRegions s) (localBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
    ⟨frame s, by simp [writableRegions], h⟩
  exact ⟨loan, e.write _ loan, e.ordinaryBacking _ ⟨frame s, by simp [writableRegions], h⟩⟩

theorem sourceLoan (e : Entry place ep s) (before : AtSockaddr ep c place s rf state log bound) :
    readLoan place s (readGPR state.machine (r 10)) 32 := by
  have src : readGPR state.machine (r 10) = (input s).base :=
    (readGPR_known before.reached.regs .a0).trans before.args.endpoint
  rw [src]
  intro i hi
  have h := offset_in_region (e.valid (input s) (by simp [stableRegions])) hi
  have loan : inRegions (readableRegions s) ((input s).base + BitVec.ofNat 64 i) :=
    ⟨input s, by simp [readableRegions], h⟩
  exact ⟨loan, e.read _ loan, e.ordinaryBacking _ ⟨input s, by simp [readableRegions], h⟩⟩

theorem targetLoan (e : Entry place ep s) (before : AtSockaddr ep c place s rf state log bound) :
    writeLoan place s (readGPR state.machine (r 12)) 32 := by
  have dst : readGPR state.machine (r 12) = (scratch s).address :=
    (readGPR_known before.reached.regs .a2).trans before.args.output
  rw [dst]
  exact localWrite e 64 32 (by decide)

theorem childEncoding {u : Machine} (e : Entry place ep s) (kept : Kept place s s u)
    (args : ChildArguments s ep u) :
    Encoded (sockaddrPlacement place u) u ep := by
  have valid := e.valid (input s) (by simp [stableRegions])
  have tag : WordAt place u ((input s).base + 8#64) (family ep).toBitVec := by
    apply WordAt.immutable e (region := input s) (by simp [stableRegions]) kept
      (region_span valid (offset := 8) (by change 8 + 8 ≤ 32; decide))
    have orig := e.encoded
    cases ep <;> exact orig.2.1
  have port : WordAt place u (input s).base (mappedBytes (memoryView place s) (input s).base 8) := by
    apply WordAt.immutable e (region := input s) (by simp [stableRegions]) kept _ rfl
    intro i hi
    exact offset_in_region valid (show i < 32 by omega)
  have byte (i : Nat) (hi : i < 16) :=
    stableByte e ⟨kept.runtime e, kept.memory⟩ ⟨input s, by simp [stableRegions], offset_in_region valid (show 16 + i < 32 by omega)⟩
  have orig := e.encoded
  cases ep <;> simp only [Encoded, args.src] <;>
    exact ⟨orig.1, tag, (congrArg (BitVec.truncate 16) port).trans orig.2.2.1,
      fun i => (byte i.val (by have := i.isLt; omega)).trans (orig.2.2.2 i)⟩

theorem childPeer {u : Machine} {a : Address} (e : Entry place ep s) (args : ChildArguments s ep u)
    (peer : Peer place s a) : Discv5.ShellSockaddr.RISCV64.Linux.Peer (sockaddrPlacement place u) u a := by
  refine ⟨peer.1, ?_, ?_⟩
  · intro v lease alias
    unfold Discv5.ShellSockaddr.RISCV64.Linux.leased at lease
    rw [args.src, args.pc] at lease
    rcases lease with code | inputHit
    · exact peer.2.2 _ ⟨sockaddrCode s, by simp [stableRegions, executableRegions], code⟩ alias
    · exact peer.2.2 _ ⟨input s, by simp [stableRegions], inputHit⟩ alias
  · rintro ⟨v, owned, alias⟩
    rw [args.dst] at owned
    exact peer.2.1 ⟨v, ⟨frame s, by simp [writableRegions], (sockaddrRegion e).2 v owned⟩, alias⟩

theorem childLive (e : Entry place ep s) {region : Region} (member : region ∈ executableRegions s)
    (size : 0 < region.size) : region.base ≠ link s := by
  intro eq
  apply e.returnOutside
  refine ⟨region, member, ?_⟩
  rw [← eq]
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    offset_in_region (e.valid region (by simp [stableRegions, member])) size

end Discv5.ShellOpen.RISCV64.Linux
