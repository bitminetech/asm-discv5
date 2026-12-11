import Proofs.Discv5NodeAddRISCV64Equal
import Proofs.Discv5NodeAddRISCV64Return

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine nodePrefix readNodeId)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

theorem node_prefix_congr {a b : LinuxMapping} {left right : Address} (start count : Nat)
    (bytes : ∀ i < count, a.byteAt (left + BitVec.ofNat 64 (start + i)) =
      b.byteAt (right + BitVec.ofNat 64 (start + i))) :
    nodePrefix a left start count = nodePrefix b right start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    unfold nodePrefix Discv5.LogDistance.RISCV64.idByte
    have first := bytes 0 (by omega)
    rw [Nat.add_zero] at first
    rw [first, ih (start + 1) (fun i fit => by
      rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc]
      exact bytes (i + 1) (by omega))]

theorem node_prefix_injective {a b : LinuxMapping} {left right : Address} (start count : Nat)
    (same : nodePrefix a left start count = nodePrefix b right start count) :
    ∀ i < count, a.byteAt (left + BitVec.ofNat 64 (start + i)) =
      b.byteAt (right + BitVec.ofNat 64 (start + i)) := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    have length : (count + 1)*8 = 8 + count*8 := by omega
    have append : Discv5.LogDistance.RISCV64.idByte a left start ++ nodePrefix a left (start + 1) count =
      Discv5.LogDistance.RISCV64.idByte b right start ++ nodePrefix b right (start + 1) count := by
      have equality := congrArg (BitVec.setWidth (8 + count*8)) same
      simp only [nodePrefix, BitVec.setWidth_setWidth_of_le _ (Nat.le_of_eq length.symm),
        BitVec.setWidth_eq] at equality
      exact equality
    intro i fit
    cases i with
    | zero =>
      simpa only [Nat.add_zero, Discv5.LogDistance.RISCV64.idByte, BitVec.extractLsb'_append_eq_left] using
        (congrArg (fun v => v.extractLsb' (count * 8) 8) append)
    | succ i =>
      rw [show start + (i + 1) = start + 1 + i by omega]
      have tails := congrArg (fun v => v.extractLsb' 0 (count * 8)) append
      dsimp only at tails
      rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at tails
      exact ih (start + 1) tails i (by omega)

private theorem state_offset_nat {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (offset : Nat) (fit : offset ≤ 2096) :
    (stateBase p s + BitVec.ofNat 64 offset).toNat = (stateBase p s).toNat + offset := by
  have extent := entry.stateExtent
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show (stateBase p s).toNat + offset < 2^64 by omega)]

theorem self_identifier_byte {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (i : Nat) (fit : i < 32) :
    (view p t).byteAt (stateBase p s + 72#64 + BitVec.ofNat 64 i) =
      (view p s).byteAt (stateBase p s + 72#64 + BitVec.ofNat 64 i) := by
  let a := stateBase p s + 72#64 + BitVec.ofNat 64 i
  have nat : a.toNat = (stateBase p s).toNat + (72 + i) := by
    unfold a
    rw [BitVec.add_assoc]
    change (stateBase p s + (BitVec.ofNat 64 72 + BitVec.ofNat 64 i)).toNat = _
    rw [← BitVec.ofNat_add]
    exact state_offset_nat entry _ (by omega)
  have within : (stateHeader p s).Contains a := by
    change (stateBase p s).toNat ≤ a.toNat ∧ a.toNat < (stateBase p s).toNat + 2096
    omega
  apply Frame.inputByte entry frame ⟨stateHeader p s, by simp [readRegions], within⟩
  rintro ⟨r, member, written⟩
  simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact entry.stackApart (stateHeader p s) (by simp) a written within
  · have lower := written.1
    change (stateBase p s + BitVec.ofNat 64 2096).toNat ≤ a.toNat at lower
    rw [state_offset_nat entry 2096 (by decide)] at lower
    omega
  · have lower := written.1
    change (stateBase p s + BitVec.ofNat 64 168).toNat ≤ a.toNat at lower
    rw [state_offset_nat entry 168 (by decide)] at lower
    omega

theorem enr_identifier_byte {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (i : Nat) (fit : i < 32) :
    (view p t).byteAt (enrBase s + BitVec.ofNat 64 i) = (view p s).byteAt (enrBase s + BitVec.ofNat 64 i) := by
  apply enr_input_unchanged entry frame
  exact offset_in_region (entry.readValid (enrInput s) (by simp [readRegions])) (show i < 128 by omega)

theorem comparison_value {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    let u := equalEntered p s t base
    Discv5.Requirements.ByteEqual.RISCV64.referenceResult (view p u) u =
      if (tableView p s).localId = (decodedRecord p s enr).id then 1 else 0 := by
  let u := equalEntered p s t base
  obtain ⟨_, left, right, cnt⟩ := equal_registers (p := p) (base := base) sp
  have leftEq : Discv5.Model.ByteEqual.RISCV64.left u = stateBase p s + 72#64 := by
    change ((equalEntered p s t base).regs.get? .x10).getD 0 = _
    rw [left]; rfl
  have rightEq : Discv5.Model.ByteEqual.RISCV64.right u = enrBase s := by
    change ((equalEntered p s t base).regs.get? .x11).getD 0 = _
    rw [right]; rfl
  have length : Discv5.Requirements.ByteEqual.RISCV64.count u = 32 := by
    change (((equalEntered p s t base).regs.get? .x12).getD 0).toNat = _
    rw [cnt]; rfl
  have memory : view p u = view p t := by
    unfold view
    rw [equal_entered_memory]
  unfold Discv5.Requirements.ByteEqual.RISCV64.referenceResult
  dsimp only
  rw [leftEq, rightEq, length, memory]
  let a := stateBase p s + 72#64
  let b := enrBase s
  change Discv5.Reference.byteEqual (fun i => (view p t).byteAt (a + BitVec.ofNat 64 i))
    (fun i => (view p t).byteAt (b + BitVec.ofNat 64 i)) 32 =
    (if readNodeId (view p s) a = readNodeId (view p s) b then 1 else 0)
  have iff : (∀ i, i < 32 → (view p t).byteAt (a + BitVec.ofNat 64 i) =
      (view p t).byteAt (b + BitVec.ofNat 64 i)) ↔ readNodeId (view p s) a = readNodeId (view p s) b := by
    constructor
    · intro every
      apply node_prefix_congr 0 32
      intro i hi
      rw [Nat.zero_add, ← self_identifier_byte entry frame i hi, ← enr_identifier_byte entry frame i hi]
      exact every i hi
    · intro sameness i hi
      have hit := node_prefix_injective 0 32 sameness i hi
      rw [Nat.zero_add] at hit
      exact (self_identifier_byte entry frame i hi).trans (hit.trans (enr_identifier_byte entry frame i hi).symm)
  by_cases same : readNodeId (view p s) a = readNodeId (view p s) b
  · rw [if_pos same]
    exact (Discv5.Reference.byteEqual_eq_one_iff _ _ _).2 (iff.mpr same)
  · rw [if_neg same]
    unfold Discv5.Reference.byteEqual
    split
    · rename_i all
      apply False.elim
      apply same
      apply iff.mp
      simpa [List.all_eq_true, List.mem_range] using all
    · rfl

end Discv5.NodeAdd.RISCV64
