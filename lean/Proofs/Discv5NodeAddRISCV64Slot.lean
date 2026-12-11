import Proofs.Discv5NodeAddRISCV64Found
import Proofs.Discv5NodeAddRISCV64Identity

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine nodePrefix readNodeId idByte)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (aligned_add)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem prefix_byte (m : LinuxMapping) (addr : Address) (start len i : Nat)
    (fit : i < len) :
    (nodePrefix m addr start len).extractLsb' (8 * (len - 1 - i)) 8 =
      m.byteAt (addr + BitVec.ofNat 64 (start + i)) := by
  induction len generalizing start i with
  | zero => omega
  | succ len ih =>
    unfold nodePrefix
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb']
    simp only [show j < 8 by omega, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
    have w : 8 * (len + 1 - 1 - i) + j < (len + 1) * 8 := by omega
    simp only [w,decide_true,Bool.true_and,BitVec.getLsbD_append]
    cases i with
    | zero =>
      have idx : 8 * (len + 1 - 1 - 0) + j = len * 8 + j := by omega
      simp only [idx,show ¬ len * 8 + j < len * 8 by omega,if_false]
      have normalize : len * 8 + j - len * 8 = j := by omega
      simp [normalize,idByte]
    | succ i =>
      have tailFit : i < len := by omega
      have small : 8 * (len + 1 - 1 - (i + 1)) + j < len * 8 := by omega
      simp only [small,if_true]
      have tail := congrArg (fun byte => byte.getLsbD j) (ih (start + 1) i tailFit)
      dsimp only at tail
      rw [BitVec.getLsbD_extractLsb'] at tail
      simp only [show j < 8 by omega,decide_true,Bool.true_and] at tail
      rw [show start + 1 + i = start + (i + 1) by omega] at tail
      rw [show 8 * (len + 1 - 1 - (i + 1)) = 8 * (len - 1 - i) by omega]
      exact tail

theorem node_id_byte (m : LinuxMapping) (addr : Address) {i : Nat} (fit : i < 32) :
    idBytes (readNodeId m addr) i = m.byteAt (addr + BitVec.ofNat 64 i) := by
  simpa only [idBytes,readNodeId,Nat.zero_add] using prefix_byte m addr 0 32 i fit

theorem slot_region {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) {i : Nat} (fit : i < 442) :
    let r : Region := ⟨slotAddress (tableView p s) i,448⟩
    r.Valid ∧ r.base.toNat % 8 = 0 ∧ r.base ≠ 0#64 ∧
    ∀ a, r.Contains a → (tableLoan p s).Contains a := by
  have stateFit := entry.stateExtent
  have tableNat : (tableBase p s).toNat = (stateBase p s).toNat + 2096 := by
    change ((stateBase p s) + 2096#64).toNat = _
    rw [BitVec.toNat_add]
    change ((stateBase p s).toNat + 2096) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have outNat : (slotAddress (tableView p s) i).toNat = (tableBase p s).toNat + 448 * i := by
    change (tableBase p s + BitVec.ofNat 64 (448 * i)).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 448 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (tableBase p s).toNat + 448 * i < 2^64 by omega)]
  have bound : (slotAddress (tableView p s) i).toNat + 448 ≤ 2^64 := by omega
  have align := entry.stateAligned
  refine ⟨bound,by rw [outNat,tableNat]; omega, ?_,?_⟩
  · intro zero
    have h := congrArg BitVec.toNat zero
    change (slotAddress (tableView p s) i).toNat = 0 at h
    omega
  · intro a inside
    have left := inside.1
    have right := inside.2
    change (slotAddress (tableView p s) i).toNat ≤ a.toNat at left
    change a.toNat < (slotAddress (tableView p s) i).toNat + 448 at right
    change (tableBase p s).toNat ≤ a.toNat ∧ a.toNat < (tableBase p s).toNat + 442 * 448
    omega

def StackFrame (p : Placement) (s t : Machine) : Prop :=
  ∀ physical, ¬OwnsStack p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?

theorem StackFrame.byte {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    (reads : Readable p s a) (apart : ¬(stack s).Contains a) :
    (view p t).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
  apply stackOnly
  rintro ⟨v,inside,alias⟩
  have distinct : v ≠ a := fun equal => apart (equal ▸ inside)
  exact entry.platform.backingSeparate v a distinct ⟨stack s,by simp [writeRegions],inside⟩
    (.inl reads) alias

theorem StackFrame.slotByte {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    {i j : Nat} (fit : i < 442) (offset : j < 448) :
    (view p t).byteAt (slotAddress (tableView p s) i + BitVec.ofNat 64 j) =
      (view p s).byteAt (slotAddress (tableView p s) i + BitVec.ofNat 64 j) := by
  obtain ⟨valid,_,_,within⟩ := slot_region entry fit
  have owned := within _ (offset_in_region valid offset)
  exact stackOnly.byte entry ⟨tableLoan p s,by simp [readRegions],owned⟩
    (fun onStack => entry.stackApart (tableLoan p s) (by simp) _ onStack owned)

theorem StackFrame.enrByte {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t)
    {j : Nat} (offset : j < 128) :
    (view p t).byteAt (enrBase s + BitVec.ofNat 64 j) =
      (view p s).byteAt (enrBase s + BitVec.ofNat 64 j) := by
  have owned : (enrInput s).Contains (enrBase s + BitVec.ofNat 64 j) :=
    offset_in_region (entry.readValid (enrInput s) (by simp [readRegions])) offset
  exact stackOnly.byte entry ⟨enrInput s,by simp [readRegions],owned⟩
    (fun onStack => entry.stackApart (enrInput s) (by simp) _ onStack owned)

end Discv5.NodeAdd.RISCV64
