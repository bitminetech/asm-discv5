import ImportedProofs.Discv5PacketDecode.ARM64.HandshakeFields

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

theorem handshake_sizes {bytes : List UInt8} (n : 34 ≤ bytes.length) :
    bytes.drop 32 = bytes[32]'(by omega) :: bytes[33]'(by omega) :: bytes.drop 34 := by
  apply List.ext_get
  · simp only [List.length_drop, List.length_cons]; omega
  · intro i left right
    change (bytes.drop 32)[i]'left = (_ :: _ :: bytes.drop 34)[i]'right
    rw [List.getElem_drop]
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_drop]
        have eq : 32 + i.succ.succ = 34 + i := by omega
        simp only [eq]

theorem handshake_too_short (data : List UInt8) (short : data.length < 131) :
    v4Auth 2 data = none := by
  by_cases enough : 34 ≤ data.length
  · rw [v4_handshake _ _ _ _ (handshake_sizes enough)]
    split
    · rename_i accepted
      have h := accepted.2.2.1
      rw [List.length_drop] at h
      omega
    · rfl
  · exact handshake_short _ (by omega)

theorem handshake_reference {data : List UInt8} (enough : 131 ≤ data.length) (limit : data.length ≤ 431)
    (sig : data[32]'(by omega) = 64) (key : data[33]'(by omega) = 33) :
    ∃ id : NodeId, id.toList = data.take 32 ∧
      v4Auth 2 data = some (.handshake id ⟨((data.drop 34).take 64).toArray⟩
        ⟨((data.drop 98).take 33).toArray⟩ ⟨(data.drop 131).toArray⟩) := by
  obtain ⟨id, enc, bytes⟩ := vectorOf_exists (n := 32) (bytes := data.take 32) (by
    rw [List.length_take, Nat.min_eq_left (by omega)])
  refine ⟨id, bytes, ?_⟩
  have accepted : data[32]'(by omega) = 64 ∧ data[33]'(by omega) = 33 ∧
      97 ≤ (data.drop 34).length ∧ (data.drop 34).length ≤ 397 := by
    refine ⟨sig, key, ?_, ?_⟩ <;> rw [List.length_drop] <;> omega
  rw [v4_handshake _ _ _ _ (handshake_sizes (by omega)), if_pos accepted, enc]
  simp [List.drop_drop]

theorem handshake_invalid {data : List UInt8} (enough : 131 ≤ data.length)
    (bad : data[32]'(by omega) ≠ 64 ∨ data[33]'(by omega) ≠ 33 ∨ 431 < data.length) :
    v4Auth 2 data = none := by
  rw [v4_handshake _ _ _ _ (handshake_sizes (by omega))]
  apply if_neg
  rintro ⟨sig, key, _, cap⟩
  rw [List.length_drop] at cap
  exact bad.elim (fun h => h sig) (fun h => h.elim (fun h => h key) (by omega))

theorem handshake_checks_agree {s : State} {data : List UInt8}
    (plain : Bytes s.mem (s.readReg64 .x24) data) (enough : 131 ≤ data.length)
    (size : (s.readReg64 .x26).toNat = data.length) :
    handshakeFailure s ↔ data[32]'(by omega) ≠ 64 ∨ data[33]'(by omega) ≠ 33 ∨ 431 < data.length := by
  have n : (authRecordCount s).toNat = data.length - 131 := by
    unfold authRecordCount
    rw [BitVec.toNat_sub_of_le (by change 131 ≤ (s.readReg64 .x26).toNat; simpa [size] using enough), size]
    rfl
  have sigEq : (data[32]'(by omega)).toBitVec = 64#8 ↔ data[32]'(by omega) = 64 :=
    UInt8.toBitVec_inj
  have keyEq : (data[33]'(by omega)).toBitVec = 33#8 ↔ data[33]'(by omega) = 33 :=
    UInt8.toBitVec_inj
  unfold handshakeFailure
  simp only [plain 32 (by omega), plain 33 (by omega), n, ne_eq, sigEq, keyEq]
  have cap : 300 < data.length - 131 ↔ 431 < data.length := by omega
  rw [cap]

theorem tag_number (flag : UInt8) (n : UInt8) :
    flag.toBitVec.zeroExtend 64 = n.toBitVec.zeroExtend 64 ↔ flag = n := by
  have eq (a b : BitVec 8) : a.zeroExtend 64 = b.zeroExtend 64 ↔ a = b := widen_eq (by decide) a b
  rw [eq, UInt8.toBitVec_inj]

theorem count_number (n : Addr) (actual constant : Nat) (known : n.toNat = actual) (small : constant < 2^64) :
    n = BitVec.ofNat 64 constant ↔ actual = constant := by
  rw [← known]
  constructor
  · rintro rfl
    exact Nat.mod_eq_of_lt small
  · intro eq
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, eq]

structure AuthResult (base : Addr) (s t : State) (h : Addr) (decoded : Option Authdata) : Prop where
  pc : t.pc = if decoded.isSome then base + 608#64 else base + 612#64
  stack : t.sp = s.sp
  live : t.status = .Running
  reject : decoded = none → t.readReg64 .x0 = 6#64
  encode : ∀ auth, decoded = some auth → authEncoding t.mem h auth ∧ recordCountZero t.mem h auth
  scope : ∀ p, ¬(⟨h + 40#64, 484⟩ : Region).Contains p → t.mem.cells p = s.mem.cells p

theorem auth_empty_record {m : Memory} {h : Addr}
    (cap : m.read64 (h + 200#64) = 324#64) (off : m.read64 (h + 208#64) = 24#64)
    (count : m.read64 (h + 216#64) = 0#64) :
    EncodedByteList m (h + 200#64) ⟨324, 24, ByteArray.empty⟩ := by
  refine ⟨cap, ?_, ?_, ?_⟩
  · rwa [BitVec.add_assoc]
  · rwa [BitVec.add_assoc]
  · exact fun i => Fin.elim0 i

end Discv5.PacketDecode.ARM64
