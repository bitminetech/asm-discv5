import ImportedProofs.Secp256k1Sign.DatagramEmptyCopyARM64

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

theorem valid : input.Valid :=
  ⟨Or.inr rfl,by decide +kernel⟩

theorem empty : reference input = none := by decide +kernel

theorem encoded : Encoded buffers input ram.read8 := by
  refine ⟨by decide +kernel,?_,?_,by decide +kernel⟩
  · have h : ∀ k : Fin 8, RecordBuild.Change.window ram.read8 (buffers.event+48) k.val =
        Action.littleByte (BitVec.ofNat 64 input.packet.size) k.val := by decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  · intro j hj
    exact False.elim (Nat.not_lt_zero _ hj)

theorem source_low {q : Address} (hit : source buffers input q) : q.toNat ≤ 0x90038 ∧
    (q.toNat < 0x60000 ∨ 0x70000 ≤ q.toNat) := by
  rcases hit with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · change j < 56 at hj
    have addr := index (b := 0x90000) (j := j) (by omega)
    change (buffers.event + BitVec.ofNat 64 j).toNat = _ at addr
    rw [addr]
    omega
  · have addr := index (b := 0x10048) (j := j) (by omega)
    change (buffers.state + 72 + BitVec.ofNat 64 j).toNat = _ at addr
    rw [addr]
    omega

theorem space : CopySpace buffers input id := by
  have loc (j : Nat) (hj : j < 65536) :
      (buffers.scratch + BitVec.ofNat 64 j).toNat = 0x60000 + j :=
    index (b := 0x60000) (j := j) (by omega)
  constructor
  · intro q hit j hj eq
    have h := (source_low hit).2
    change q = buffers.scratch + BitVec.ofNat 64 j at eq
    rw [eq,loc j hj] at h
    omega
  · intro x hx y hy eq
    have h := congrArg BitVec.toNat eq
    simp only [id,loc x hx,loc y hy] at h
    omega

theorem save : SaveAccess cpu := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  change ∀ j : Fin 12, ram.canWrite (0xe0000 + BitVec.ofNat 64 (8*j.val)) 8 = true
  decide +kernel

def entered := toEndpoint .linuxNode cpu

theorem placed : Resident entered.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,mem,_⟩ := entry_shape .linuxNode cpu save
  unfold entered
  rw [mem]
  refine ⟨fun p n => Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 12 _ _ (ram_read p n),
    fun p => writeWords_perm _ _ _ 12 p,fun p high => ?_⟩
  apply writeWords_outside _ _ _ 12
  change 8*12 ≤ (p-0xe0000#64).toNat
  rw [BitVec.toNat_sub_of_le (by change 0xe0000 ≤ p.toNat;omega)]
  change 8*12 ≤ p.toNat-0xe0000
  omega

theorem entry : Entry entered := by
  obtain ⟨pc,link,sp,_,_,dst,src,count,_,live⟩ := entry_shape .linuxNode cpu save
  refine placed.entry (pc.trans (by decide +kernel)) live (sp.trans (by decide +kernel)) ?_ ?_ ?_
  · unfold Copy.ARM64.continuation entered
    rw [link]
    decide +kernel
  · unfold Copy.ARM64.source Copy.ARM64.size entered
    rw [src,count]
    decide +kernel
  · unfold Copy.ARM64.destination Copy.ARM64.size entered
    rw [dst,count]
    decide +kernel

theorem start : Start .linuxNode buffers input cpu := by
  refine ⟨valid,space,save,rfl,rfl,encoded,?_,entry⟩
  intro q hit
  have small := (source_low hit).1
  change 96 ≤ (q-0xe0000#64).toNat
  rw [BitVec.toNat_sub]
  change 96 ≤ (2^64 - 0xe0000 + q.toNat) % 2^64
  omega

end Discv5.OnDatagram.ARM64.Example
