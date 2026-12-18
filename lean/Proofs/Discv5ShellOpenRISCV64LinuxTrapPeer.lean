import Proofs.Discv5ShellReceiveRISCV64LinuxTrapSemantics
import Proofs.Discv5ShellOpenRISCV64LinuxCursor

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

open Discv5.ShellReceive.RISCV64.Linux (Outside trapPrepare completeRegisters)
open Discv5.ShellNow.LinuxRISCV64 (userEnvCall)

theorem completeKept {place : Placement} {initial s : Machine} {mem : RAM} {allowed : Address → Prop}
    (preserved : Outside place allowed s.mem mem)
    (writable : ∀ a, allowed a → inRegions (writableRegions initial) a) (resume ret : Address) :
    Kept place initial s (complete (put s .nextPC resume) resume ret mem) := by
  have raw : Kept place initial s {s with mem := mem} := by
    refine ⟨fun _ _ => rfl, ?_, rfl, rfl, rfl, rfl⟩
    intro physical outside
    exact preserved _ (fun addr permit same => outside ⟨addr, writable addr permit, same⟩)
  exact (((raw.put .nextPC resume rfl).put .x10 ret rfl).put .nextPC resume rfl).put .PC resume rfl

theorem patchBytes {place : Placement} {owner s : Machine} {a address : Address}
    {b : BitVec 8} {n : Nat} (peer : Peer place owner a) (grant : readLoan place owner address n) :
    mappedBytes (memoryView place (patch s a b)) address n = mappedBytes (memoryView place s) address n := by
  apply Discv5.ShellSend.RISCV64.Linux.bytesViewSame
  intro i inside
  exact congrArg (fun v => v.getD 0) (patchMemory (peerReadAway peer (grant i inside).1))

theorem partialPeer (place : Placement) (m : RAM) (a address : Address) (b : BitVec 8)
    {n : Nat} (words : List (Fin n × UInt8))
    (away : ∀ i < n, place.backing (address + BitVec.ofNat 64 i) ≠ a) :
    storePartial place (m.insert a.toNat b) address words =
      (storePartial place m address words).insert a.toNat b :=
  foldPeer words (fun item => place.backing (address + BitVec.ofNat 64 item.1.val))
    (fun item => item.2.toBitVec) a b (fun i _ => away i.1.val i.1.isLt) m

variable {op : Operation} {place : Placement} {owner s : Machine} {a : Address} {b : BitVec 8}

theorem argumentsPatch (peer : Peer place owner a) (loan : trapLoan place owner s op) :
    arguments place (patch s a b) op = arguments place s op := by
  cases op <;> simp only [arguments, readGPRPatch]
  case setOption => rw [patchBytes peer loan]
  case name => rw [patchBytes peer loan.2.1]
  case bind =>
    apply congrArg (Call.bind _ _ _ _)
    apply List.map_congr_left
    intro i fits
    have away := peerReadAway peer (loan i (List.mem_range.mp fits)).1
    exact congrArg (fun v => UInt8.ofBitVec (v.getD 0))
      (patchMemory (s := s) (b := b) away)

theorem writesPeer (peer : Peer place owner a) (grant : trapLoan place owner s op)
    (c : Exchange) :
    applyWrites place (patch s a b).mem (readGPR (patch s a b) (r 11))
        (readGPR (patch s a b) (r 12)) (changes c op) =
      (applyWrites place s.mem (readGPR s (r 11)) (readGPR s (r 12)) (changes c op)).insert a.toNat b := by
  rw [readGPRPatch, readGPRPatch]
  cases op <;> try rfl
  have apart {p : Address} {n : Nat} (w : writeLoan place owner p n) (i : Nat) (fit : i < n) :
      place.backing (p + BitVec.ofNat 64 i) ≠ a :=
    fun same => peer.2.1 ⟨_, (w i fit).1, same⟩
  simp only [patch, changes, applyWrites,
    partialPeer place _ _ _ _ _ (apart grant.1), partialPeer place _ _ _ _ _ (apart grant.2.2)]

def called (place : Placement) (s : Machine) (c : Exchange) (op : Operation) :=
  resume place s (put s .nextPC (pc s + 4)) c op

theorem patchTrap {ep : UDPEndpoint} {slot : Slot}
    (entry : Entry place ep owner) (kept : Kept place owner owner s)
    (address : s.regs.get? .PC = some (sitePC (pc owner) slot))
    (offset : (siteAt slot).offset = trapOffset op)
    (ins : (siteAt slot).instr = .ECALL ())
    (grant : trapLoan place owner s op) (c : Exchange) (peer : Peer place owner a) :
    Replay place c (patch owner a b) (patch s a b)
      [.trap (pc s) (granulesAt (pc s) (siteAt slot).encoding) (arguments place s op)]
      [observed place s c op] (patch (called place s c op) a b) := by
  have checked := entry.patched peer b
  have frame := Kept.patched (a := a) (b := b) kept
  have stable := frame.runtime checked
  have actual := currentAt_of_entry checked ⟨stable, frame.memory⟩ (slotListed slot) address
  have prepared := trapPrepare (stable.1.trans checked.user) address
  have granted : trapLoan place (patch owner a b) (patch s a b) op := by
    cases op <;> simp only [trapLoan, readGPRPatch] <;> exact grant
  have step := Replay.trap (c := c) (siteAt slot) actual op offset ins granted prepared (.done _)
  have same : resume place (patch s a b) (put (patch s a b) .nextPC (pc (patch s a b) + 4)) c op =
      patch (called place s c op) a b := by
    unfold resume
    rw [writesPeer peer grant]
    rfl
  unfold observed at step ⊢
  rw [same, argumentsPatch peer grant] at step
  exact step

end Discv5.ShellOpen.RISCV64.Linux
