import ImportedProofs.Secp256k1Sign.DatagramEmptyMountX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

open Discv5.PacketDecode.X86_64 (Images Bytes protocolBytes)
open Crypto.AES128CTR.X86_64 (CtrCodeLoaded CtrLiteralsLoaded)

variable {m : Mem} {s : Cpu}

theorem Resident.load (r : Resident m) : LoadBE.X86_64.ImageLoaded 0x2304a0 m := by
  unfold LoadBE.X86_64.ImageLoaded LoadBE.X86_64.memoryImage
  let f := fun j : Nat => UInt8.ofBitVec (contents (0x2304a0#64 + BitVec.ofNat 64 j))
  refine Eq.trans (b := (List.range LoadBE.X86_64.byteImage.length).map f) ?_ (by unfold f;decide +kernel)
  apply List.map_congr_left
  intro j hj
  apply congrArg UInt8.ofBitVec
  have bound : j < 26 := List.mem_range.mp hj
  have h := index (b := 0x2304a0) (j := j) (by omega)
  change (0x2304a0#64 + BitVec.ofNat 64 j).toNat = _ at h
  exact r (0x2304a0#64 + BitVec.ofNat 64 j) (by omega) (by omega)

theorem ctr_index (k : CtrRoutine) {j : Nat} (hj : j < Crypto.Keccak256.byteLength k.bytes) :
    (k.address decoder.ctr + BitVec.ofNat 64 j).toNat = 0x236280 + (k.offset+j) ∧
      k.offset+j < 6328 := by
  obtain ⟨size,limit⟩ := layout k
  rw [CtrRoutine.address,BitVec.add_assoc,← BitVec.ofNat_add]
  change (BitVec.ofNat 64 0x236280 + BitVec.ofNat 64 (k.offset+j)).toNat = _ ∧ _
  rw [index (by omega)]
  exact ⟨rfl,by omega⟩

theorem Resident.ctr (a : Resident s.mem) : CtrCodeLoaded decoder.ctr s := by
  intro k j hj
  obtain ⟨addr,small⟩ := ctr_index k hj
  have slot := selected k j ((layout k).1 ▸ hj)
  change UInt8.ofBitVec (s.mem.read (k.address decoder.ctr + BitVec.ofNat 64 j)) = _
  rw [a _ (by omega) (by omega)]
  simp only [contents,addr,if_neg (show ¬0x236280+(k.offset+j) < 1048576 by omega),
    if_neg (show ¬0x236280+6328 ≤ 0x236280+(k.offset+j) by omega),
    if_pos (show 0x236280 ≤ 0x236280+(k.offset+j) by omega),Nat.add_sub_cancel_left,slot]

theorem Resident.constants (a : Resident m) : CtrLiteralsLoaded decoder.ctr m := by
  intro i
  have size : i.val < 168 := i.isLt
  change m.read (BitVec.ofNat 64 (0x236280+6328) + BitVec.ofNat 64 i.val) = _
  have addr := index (b := 0x236280+6328) (j := i.val) (by omega)
  rw [a _ (by omega) (by omega)]
  simp only [contents,addr,if_neg (show ¬0x236280+6328+ i.val < 1048576 by omega),
    if_pos (show 0x236280+6328 ≤ 0x236280+6328+ i.val by omega),Nat.add_sub_cancel_left]
  exact congrArg UInt8.toBitVec (getElem!_pos literals i.val i.isLt)

theorem Resident.images (a : Resident s.mem) : Images decoder s := by
  refine ⟨?_,a.move,a.load,a.ctr,a.constants⟩
  intro j hj
  change j < 759 at hj
  change s.mem.read (BitVec.ofNat 64 0x230e50 + BitVec.ofNat 64 j) = _
  have addr := index (b := 0x230e50) (j := j) (by omega)
  rw [a _ (by omega) (by omega)]
  simp only [contents,addr,Nat.add_sub_cancel_left,
    if_neg (show ¬0x230e50+j < 1048576 by omega),
    if_neg (show ¬0x236280+6328 ≤ 0x230e50+j by omega),
    if_neg (show ¬0x236280 ≤ 0x230e50+j by omega),
    if_neg (show ¬0x234390 ≤ 0x230e50+j by omega),
    if_neg (show ¬0x2314f0 ≤ 0x230e50+j by omega),
    if_pos (show 0x230e50 ≤ 0x230e50+j by omega)]

theorem Resident.protocol (a : Resident m) : Bytes m decoder.protocol.base protocolBytes := by
  have expected : ∀ k : Fin 6, let q := decoder.protocol.base + BitVec.ofNat 64 k.val
      0x230000 ≤ q.toNat ∧ q.toNat < 0x238000 ∧
        contents q = protocolBytes[k.val]!.toBitVec := by decide +kernel
  intro j hj
  obtain ⟨lo,hi,val⟩ := expected ⟨j,hj⟩
  exact (a _ lo hi).trans (val.trans (congrArg UInt8.toBitVec (getElem!_pos protocolBytes j hj)))

end Discv5.OnDatagram.X86_64.Example
