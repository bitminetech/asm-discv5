import Proofs.Discv5ENRTextDecodeRISCV64Data

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

inductive Binary where
  | add | subtract | join | shiftRight

def Binary.op : Binary → rop
  | .add => .ADD
  | .subtract => .SUB
  | .join => .OR
  | .shiftRight => .SRL

def Binary.apply (op : Binary) (a b : Address) : Address :=
  match op with
  | .add => a + b
  | .subtract => a - b
  | .join => a ||| b
  | .shiftRight => a >>> (b.truncate 6).toNat

theorem binary_execute {s t : Machine} (op : Binary) (left right dst : regidx) (a b : Address)
    (readsLeft : (rX_bits left).run s = .ok a s) (readsRight : (rX_bits right).run s = .ok b s)
    (written : (wX_bits dst (op.apply a b)).run s = .ok () t) :
    (execute_RTYPE right left dst op.op).run s = .ok (.Retire_Success ()) t := by
  cases op <;>
    simp only [Binary.op,execute_RTYPE,run_bind,run_pure,readsLeft,readsRight] <;>
    simp only [Binary.apply] at written <;> erw [written] <;> rfl

theorem andi_execute {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (reads : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (value &&& imm.signExtend 64)).run s = .ok () t) :
    (execute_ITYPE imm src dst .ANDI).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_ITYPE,run_bind,run_pure,reads]
  erw [show sign_extend (m:=64) imm = imm.signExtend 64 from rfl,written]
  rfl

inductive Shift where
  | left | right

def Shift.op : Shift → sop
  | .left => .SLLI
  | .right => .SRLI

def Shift.apply (op : Shift) (a : Address) (amount : BitVec 6) : Address :=
  match op with
  | .left => a <<< amount.toNat
  | .right => a >>> amount.toNat

theorem shift_execute {s t : Machine} (op : Shift) (imm : BitVec 6) (src dst : regidx) (value : Address)
    (reads : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (op.apply value imm)).run s = .ok () t) :
    (execute_SHIFTIOP imm src dst op.op).run s = .ok (.Retire_Success ()) t := by
  have extract : Sail.BitVec.extractLsb imm (((↑LeanRV64D.Functions.log2_xlen : Int) - 1).toNat) 0 = imm := by
    change imm.extractLsb' 0 6 = imm
    exact BitVec.extractLsb'_eq_self
  cases op <;>
    simp only [Shift.op,execute_SHIFTIOP,run_bind,run_pure,reads,extract,Sail.shift_bits_left,
      Sail.shift_bits_right] <;>
    simp only [Shift.apply] at written <;> erw [written] <;> rfl

private theorem narrow_int (w k : Nat) (h : k ≤ w) (n : Int) :
    (BitVec.ofInt w n).setWidth k = BitVec.ofInt k n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofInt]
  apply Int.ofNat_inj.mp
  rw [← Int.ofNat_mod_ofNat,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos _))),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos _)))]
  exact Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 h))

private theorem truncate_signed_product (a b : Address) :
    mult_to_bits_half .Signed .Signed a b .Low = a*b := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int
  change (((BitVec.ofInt 129 (a.toInt*b.toInt)).extractLsb' 0 128).extractLsb' 0 64).setWidth 64 = _
  rw [BitVec.setWidth_eq,← BitVec.setWidth_ushiftRight_eq_extractLsb,BitVec.ushiftRight_zero,
    ← BitVec.setWidth_ushiftRight_eq_extractLsb,BitVec.ushiftRight_zero,
    narrow_int 129 128 (by decide),narrow_int 128 64 (by decide),
    BitVec.ofInt_mul,BitVec.ofInt_toInt,BitVec.ofInt_toInt]

theorem mul_execute {s t : Machine} (left right dst : regidx) (a b : Address)
    (readsLeft : (rX_bits left).run s = .ok a s) (readsRight : (rX_bits right).run s = .ok b s)
    (written : (wX_bits dst (a*b)).run s = .ok () t) :
    (execute_MUL right left dst ⟨.Low,.Signed,.Signed⟩).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_MUL,run_bind,run_pure,readsLeft,readsRight]
  erw [truncate_signed_product,written]
  rfl

theorem binary_at {p : Placement} {s : Machine} {base : Address} (i : Fin 144) (op : Binary)
    (left right dst : GPR) (a b : Address) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .RTYPE (right.index,left.index,dst.index,op.op))
    (getLeft : left.get s = some a) (getRight : right.get s = some b) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    (retireWithin base).run s = .ok true (put (dst.set (put s .nextPC next) (op.apply a b)) .PC next) := by
  intro next
  let stage := put s .nextPC next
  have ha : left.get stage = some a := by unfold stage; rw [GPR.get_next]; exact getLeft
  have hb : right.get stage = some b := by unfold stage; rw [GPR.get_next]; exact getRight
  have exec : (executeScalar (siteAt i).scalar).run stage =
      .ok (.Retire_Success ()) (dst.set stage (op.apply a b)) := by
    rw [opcode]
    exact binary_execute op left.index right.index dst.index a b
      (GPR.run_get stage left a ha) (GPR.run_get stage right b hb) (GPR.run_set stage dst _)
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc exec
    ((GPR.set_next stage dst _).trans (read_put _ _ _))

theorem andi_at {p : Placement} {s : Machine} {base : Address} (i : Fin 144) (src dst : GPR)
    (imm : BitVec 12) (value : Address) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .ITYPE (imm,src.index,dst.index,.ANDI))
    (read : src.get s = some value) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    (retireWithin base).run s = .ok true (put (dst.set (put s .nextPC next) (value &&& imm.signExtend 64)) .PC next) := by
  intro next
  let stage := put s .nextPC next
  have source : src.get stage = some value := by unfold stage; rw [GPR.get_next]; exact read
  have exec : (executeScalar (siteAt i).scalar).run stage =
      .ok (.Retire_Success ()) (dst.set stage (value &&& imm.signExtend 64)) := by
    rw [opcode]
    exact andi_execute imm src.index dst.index value (GPR.run_get stage src value source) (GPR.run_set stage dst _)
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc exec
    ((GPR.set_next stage dst _).trans (read_put _ _ _))

theorem shift_at {p : Placement} {s : Machine} {base : Address} (i : Fin 144) (op : Shift) (src dst : GPR)
    (imm : BitVec 6) (value : Address) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .SHIFTIOP (imm,src.index,dst.index,op.op))
    (read : src.get s = some value) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    (retireWithin base).run s = .ok true (put (dst.set (put s .nextPC next) (op.apply value imm)) .PC next) := by
  intro next
  let stage := put s .nextPC next
  have source : src.get stage = some value := by unfold stage; rw [GPR.get_next]; exact read
  have exec : (executeScalar (siteAt i).scalar).run stage =
      .ok (.Retire_Success ()) (dst.set stage (op.apply value imm)) := by
    rw [opcode]
    exact shift_execute op imm src.index dst.index value (GPR.run_get stage src value source) (GPR.run_set stage dst _)
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc exec
    ((GPR.set_next stage dst _).trans (read_put _ _ _))

theorem multiply_at {p : Placement} {s : Machine} {base : Address} (i : Fin 144)
    (left right dst : GPR) (a b : Address) (cursor : Cursor p base i s)
    (opcode : (siteAt i).scalar = .MUL (right.index,left.index,dst.index,⟨.Low,.Signed,.Signed⟩))
    (getLeft : left.get s = some a) (getRight : right.get s = some b) :
    let next := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
    (retireWithin base).run s = .ok true (put (dst.set (put s .nextPC next) (a*b)) .PC next) := by
  intro next
  let stage := put s .nextPC next
  have ha : left.get stage = some a := by unfold stage; rw [GPR.get_next]; exact getLeft
  have hb : right.get stage = some b := by unfold stage; rw [GPR.get_next]; exact getRight
  have exec : (executeScalar (siteAt i).scalar).run stage =
      .ok (.Retire_Success ()) (dst.set stage (a*b)) := by
    rw [opcode]
    exact mul_execute left.index right.index dst.index a b
      (GPR.run_get stage left a ha) (GPR.run_get stage right b hb) (GPR.run_set stage dst _)
  exact retire_fetched (site_mem i) cursor.ordinary rfl cursor.pc exec
    ((GPR.set_next stage dst _).trans (read_put _ _ _))

end Discv5.ENRTextDecode.RISCV64
