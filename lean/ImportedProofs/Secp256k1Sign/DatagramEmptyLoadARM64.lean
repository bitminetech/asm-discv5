import ImportedProofs.Secp256k1Sign.DatagramEmptyTransferARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

variable {t u : State} {xs ys : List Copy.ARM64.Observation}
  (a : CopiedPacket .linuxNode buffers input cpu t u xs ys)

theorem off (j : Nat) (hj : j < 32) :
    96 ≤ (buffers.scratch + BitVec.ofNat 64 j - (cpu.sp-96)).toNat := by
  have h : ∀ k : Fin 32, 96 ≤ (0x60000#64 + BitVec.ofNat 64 k.val - 0xe0000#64).toNat :=
    by decide +kernel
  exact h ⟨j,hj⟩

theorem state : cpu.mem.read64 (buffers.scratch+8) = buffers.state := by decide +kernel

attribute [local irreducible] runDecoded Memory.read8 Memory.read64 normalized

include a in
theorem second_resident : Resident u.mem := by
  have h := a.start.prepare a.first a.transfer
  have r := first_resident a.first
  have moved : Resident (toPayload .linuxNode (normalized t)).mem := by
    rw [h.memory,first_memory a.first]
    unfold packetMemory writePrefix
    exact ((r.store (p := buffers.scratch+8080+16) (by decide +kernel) _).store
      (p := buffers.scratch+8080) (by decide +kernel) _).store
      (p := buffers.scratch+8080+8) (by decide +kernel) _
  exact moved.copy h.next a.second (by decide +kernel)

structure Mounted (v : State) : Prop where
  resident : Resident v.mem
  top : v.sp = 0xe0000
  link : v.readReg64 .lr = 0x24259c
  src : v.readReg64 .x0 = 0x61f90
  node : v.readReg64 .x1 = 0x10048
  out : v.readReg64 .x2 = 0x60088

include a in
theorem mounted : Mounted (toDecoder .linuxNode u) := by
  have h := a.start.prepare a.first a.transfer
  have post := second_resident a
  obtain ⟨_,pc,sp,_,ctx,packet⟩ := h.copied a.start a.first a.second
  have ptr := ((a.state off).word 8 (by decide)).trans state
  obtain ⟨_,link,mem,top,_,_,src,node,out⟩ :=
    handoff .linuxNode cpu.pc buffers u pc (post.read _ _) ctx packet ptr
  exact ⟨by rw [mem];exact post,top.trans sp,link,src,node,out⟩

end Discv5.OnDatagram.ARM64.Example
