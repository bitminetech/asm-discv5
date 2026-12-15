import ImportedProofs.Discv5ENRDecode.RISCV64.Literals

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)
variable {prev key : Record} {wire : ByteArray}

open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

def pack2 (x0 x1 : BitVec 8) : Addr := ((x0.zeroExtend 64) ||| ((x1.zeroExtend 64) <<< 8))

def pack3 (x0 x1 x2 : BitVec 8) : Addr := (((x0.zeroExtend 64) ||| ((x1.zeroExtend 64) <<< 8)) ||| ((x2.zeroExtend 64) <<< 16))

def pack4 (x0 x1 x2 x3 : BitVec 8) : Addr := ((((x0.zeroExtend 64) ||| ((x1.zeroExtend 64) <<< 8)) ||| ((x2.zeroExtend 64) <<< 16)) ||| ((x3.zeroExtend 64) <<< 24))

local macro "packed_bit " h:ident : tactic =>
  `(tactic| simpa (disch := omega) only [pack2, pack3, pack4, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
        BitVec.zeroExtend_eq_setWidth, Nat.blt_eq, decide_eq_true, decide_eq_false_iff_not,
        BitVec.getLsbD_of_ge, Nat.add_sub_cancel, Nat.add_zero, Nat.sub_zero,
        Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and, Bool.true_and,
        Bool.or_false, Bool.false_or] using $h)

theorem pack2_eq (x0 x1 y0 y1 : BitVec 8) :
    pack2 x0 x1 = pack2 y0 y1 ↔
    x0 = y0 ∧ x1 = y1 := by
  constructor
  · intro eq
    refine ⟨?_, ?_⟩
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 0)) eq
      packed_bit bit
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 8)) eq
      packed_bit bit
  · rintro ⟨rfl, rfl⟩
    rfl

def name2 (wire : ByteArray) (key : Record) : Addr :=
  pack2 wire.data[key.offset + 0]!.toBitVec wire.data[key.offset + 1]!.toBitVec

theorem name2_eq (fit : key.offset + key.length ≤ wire.size) (width : key.length = 2)
    (y0 y1 : UInt8) :
    name2 wire key = pack2 y0.toBitVec y1.toBitVec ↔
    wireRowBytes wire key = ⟨#[y0,y1]⟩ := by
  have bytes : (wireRowBytes wire key).data.toList =
      [wire.data[key.offset + 0]!, wire.data[key.offset + 1]!] := by
    rw [← row_bytes fit, rowBytes, width]
    rfl
  have arr (a b : ByteArray) : a = b ↔ a.data.toList = b.data.toList :=
    ⟨fun eq => eq ▸ rfl, fun eq => ByteArray.ext (Array.toList_inj.mp eq)⟩
  rw [name2, pack2_eq, arr, bytes]
  simp only [UInt8.toBitVec_inj, List.cons.injEq, and_true]

theorem pack3_eq (x0 x1 x2 y0 y1 y2 : BitVec 8) :
    pack3 x0 x1 x2 = pack3 y0 y1 y2 ↔
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 := by
  constructor
  · intro eq
    refine ⟨?_, ?_, ?_⟩
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 0)) eq
      packed_bit bit
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 8)) eq
      packed_bit bit
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 16)) eq
      packed_bit bit
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

def name3 (wire : ByteArray) (key : Record) : Addr :=
  pack3 wire.data[key.offset + 0]!.toBitVec wire.data[key.offset + 1]!.toBitVec wire.data[key.offset + 2]!.toBitVec

theorem name3_eq (fit : key.offset + key.length ≤ wire.size) (width : key.length = 3)
    (y0 y1 y2 : UInt8) :
    name3 wire key = pack3 y0.toBitVec y1.toBitVec y2.toBitVec ↔
    wireRowBytes wire key = ⟨#[y0,y1,y2]⟩ := by
  have bytes : (wireRowBytes wire key).data.toList =
      [wire.data[key.offset + 0]!, wire.data[key.offset + 1]!, wire.data[key.offset + 2]!] := by
    rw [← row_bytes fit, rowBytes, width]
    rfl
  have arr (a b : ByteArray) : a = b ↔ a.data.toList = b.data.toList :=
    ⟨fun eq => eq ▸ rfl, fun eq => ByteArray.ext (Array.toList_inj.mp eq)⟩
  rw [name3, pack3_eq, arr, bytes]
  simp only [UInt8.toBitVec_inj, List.cons.injEq, and_true]

theorem pack4_eq (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 8) :
    pack4 x0 x1 x2 x3 = pack4 y0 y1 y2 y3 ↔
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 := by
  constructor
  · intro eq
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 0)) eq
      packed_bit bit
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 8)) eq
      packed_bit bit
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 16)) eq
      packed_bit bit
    · have bit := congrArg (fun a : Addr => a.getLsbD (i + 24)) eq
      packed_bit bit
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

def name4 (wire : ByteArray) (key : Record) : Addr :=
  pack4 wire.data[key.offset + 0]!.toBitVec wire.data[key.offset + 1]!.toBitVec wire.data[key.offset + 2]!.toBitVec wire.data[key.offset + 3]!.toBitVec

theorem name4_eq (fit : key.offset + key.length ≤ wire.size) (width : key.length = 4)
    (y0 y1 y2 y3 : UInt8) :
    name4 wire key = pack4 y0.toBitVec y1.toBitVec y2.toBitVec y3.toBitVec ↔
    wireRowBytes wire key = ⟨#[y0,y1,y2,y3]⟩ := by
  have bytes : (wireRowBytes wire key).data.toList =
      [wire.data[key.offset + 0]!, wire.data[key.offset + 1]!, wire.data[key.offset + 2]!, wire.data[key.offset + 3]!] := by
    rw [← row_bytes fit, rowBytes, width]
    rfl
  have arr (a b : ByteArray) : a = b ↔ a.data.toList = b.data.toList :=
    ⟨fun eq => eq ▸ rfl, fun eq => ByteArray.ext (Array.toList_inj.mp eq)⟩
  rw [name4, pack4_eq, arr, bytes]
  simp only [UInt8.toBitVec_inj, List.cons.injEq, and_true]

end Discv5.ENRDecode.RISCV64
