import ImportedProofs.Secp256k1Sign.DatagramEmptyRightsRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.PacketDecode.RISCV64 (scope inputBuffer nodeIdBuffer headerBuffer stackBuffer
  imageRegion protocolRegion ctrRegion constantRegion linkedAddress ctrAddress literalAddress
  fetchExtent protocolBytes Readable Writable WrapperLoaded DatagramLoader)
open Discv5.MessageDecrypt.RISCV64 (childView child_executable child_code_readonly child_scoped)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (CtrCodeLoaded CtrLiteralsLoaded)

variable {s : CPU} {m : RegisterMachine}

theorem image_index {b j : Nat} (h : b+j < 2^64) :
    (BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = b+j := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem ctr_index (k : CtrRoutine) {j : Nat} (hj : j < Crypto.Keccak256.byteLength k.bytes) :
    (k.address (ctrAddress .node) + BitVec.ofNat 64 j).toNat = 0x469d0 + (k.offset+j) ∧
      k.offset+j < 6266 := by
  obtain ⟨size,limit⟩ := layout k
  rw [CtrRoutine.address,BitVec.add_assoc,← BitVec.ofNat_add]
  change (BitVec.ofNat 64 0x469d0 + BitVec.ofNat 64 (k.offset+j)).toNat = _ ∧ _
  exact ⟨image_index (by omega),by omega⟩

theorem Mounted.ctr (a : Mounted s) (h : Running runtime m s) :
    CtrCodeLoaded (ctrAddress .node) (childView loan s).mem := by
  constructor
  · intro k j hj
    obtain ⟨addr,small⟩ := ctr_index k hj
    have slot := selected k j ((layout k).1 ▸ hj)
    change UInt8.ofBitVec (s.mem.read8 (k.address (ctrAddress .node) + BitVec.ofNat 64 j)) = _
    rw [a.image _ (by unfold executable;omega)]
    simp only [contents,addr,if_neg (show ¬(0x469d0+(k.offset+j) < 0x40000 ∨
      0x50000 ≤ 0x469d0+(k.offset+j)) by omega),
      if_neg (show ¬0x469d0+6266 ≤ 0x469d0+(k.offset+j) by omega),
      if_pos (show 0x469d0 ≤ 0x469d0+(k.offset+j) by omega),Nat.add_sub_cancel_left,slot]
  · intro k j hj
    have p := inside (ctr_bounds k).1 (i := j) (by change j < Crypto.Keccak256.byteLength k.bytes + 2;omega)
    have x : PacketDecode.RISCV64.executable .node (k.address (ctrAddress .node) + BitVec.ofNat 64 j) :=
      .inr (.inr (.inr ⟨k,p⟩))
    exact immutable h _ (decoder_text _ x) (.inl (.inr (.inr (.inr (.inr x)))))

theorem Mounted.constants (a : Mounted s) (h : Running runtime m s) :
    CtrLiteralsLoaded (ctrAddress .node) (childView loan s).mem := by
  have known : ∀ i : Fin 30, let q := Crypto.AES128CTR.RISCV64.literalAddress (ctrAddress .node) i
      (0x40000 ≤ q.toNat ∧ q.toNat < 0x50000) ∧
      (0x469d0+6266 ≤ q.toNat ∧ q.toNat < 0x469d0+6266+30) ∧
      contents q = literals[i.val].toBitVec := by decide +kernel
  exact ⟨fun i => (a.image _ (known i).1).trans (known i).2.2,
    fun i => immutable h _ (known i).1 (.inl (.inr (.inr (.inr (.inl (known i).2.1)))))⟩

theorem Mounted.wrapper (a : Mounted s) :
    WrapperLoaded .node (PacketDecode.RISCV64.linkedAddress .node) (childView loan s).mem := by
  intro j hj
  change j < 574 at hj
  change s.mem.read8 (BitVec.ofNat 64 0x41ac0 + BitVec.ofNat 64 j) = _
  have addr := image_index (b := 0x41ac0) (j := j) (by omega)
  rw [a.image _ (by unfold executable;omega)]
  simp only [contents,addr,Nat.add_sub_cancel_left,
    if_neg (show ¬(0x41ac0+j < 0x40000 ∨ 0x50000 ≤ 0x41ac0+j) by omega),
    if_neg (show ¬0x469d0+6266 ≤ 0x41ac0+j by omega),
    if_neg (show ¬0x469d0 ≤ 0x41ac0+j by omega),
    if_neg (show ¬0x44c70 ≤ 0x41ac0+j by omega),
    if_neg (show ¬0x41fc8 ≤ 0x41ac0+j by omega),
    if_pos (show 0x41ac0 ≤ 0x41ac0+j by omega)]

end Discv5.OnDatagram.RISCV64.Example
