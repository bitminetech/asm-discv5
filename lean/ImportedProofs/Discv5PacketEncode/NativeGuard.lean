import ImportedProofs.Discv5PacketEncode.Guard

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

abbrev Word64 := BitVec 64

/-- Actual unsigned comparisons and wrapping arithmetic before the first
    write. Header length includes the unmasked IV. -/
def nativeCheck (flag record message capacity : Word64) : Choice :=
  let auth := if flag = 0#64 then some 32#64 else if flag = 1#64 then some 24#64
    else if flag = 2#64 ∧ record ≤ 300#64 then some (record + 131#64) else none
  match auth with
  | none => .invalid
  | some n =>
    let header := n + 39#64
    let total := if flag = 1#64 then header else header + (message + 16#64)
    if 1280#64 < total then .invalid else if capacity < 24#64 then .short
    else if capacity - 24#64 < total then .short else .write header.toNat total.toNat

variable {s : Sizes} {n : Nat}

def Sizes.Fits (s : Sizes) :=
  s.record < 2^64 ∧ s.message + 486 < 2^64 ∧ s.capacity < 2^64

private theorem auth_value (s : Sizes) (fits : s.Fits) :
    (if s.flag.toBitVec = 0#64 then some 32#64 else if s.flag.toBitVec = 1#64 then some 24#64
     else if s.flag.toBitVec = 2#64 ∧ BitVec.ofNat 64 s.record ≤ 300#64
       then some (BitVec.ofNat 64 s.record + 131#64) else none) =
      s.auth.map (BitVec.ofNat 64) := by
  have bound : (BitVec.ofNat 64 s.record).toNat = s.record := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits.1]
  have same (v : UInt64) : s.flag.toBitVec = v.toBitVec ↔ s.flag = v := UInt64.toBitVec_inj
  simp only [show s.flag.toBitVec = 0#64 ↔ s.flag = 0 from same 0,
    show s.flag.toBitVec = 1#64 ↔ s.flag = 1 from same 1,
    show s.flag.toBitVec = 2#64 ↔ s.flag = 2 from same 2,
    show BitVec.ofNat 64 s.record ≤ 300#64 ↔ s.record ≤ 300 by rw [BitVec.le_def,bound]; rfl]
  unfold Sizes.auth
  split
  · rfl
  split
  · rfl
  split
  · simp only [Option.map_some,Option.some.injEq]
    rw [Nat.add_comm,BitVec.ofNat_add]
  · rfl

theorem native_choice (s : Sizes) (fits : s.Fits) :
    nativeCheck s.flag.toBitVec (BitVec.ofNat 64 s.record)
      (BitVec.ofNat 64 s.message) (BitVec.ofNat 64 s.capacity) = s.choose := by
  simp only [nativeCheck,Sizes.choose]
  rw [auth_value _ fits]
  cases auth : s.auth with
  | none => rfl
  | some n =>
    obtain ⟨lo,hi⟩ := size_bounds auth
    have header : (BitVec.ofNat 64 n + 39#64).toNat = 39+n := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (39#64).toNat = 39 by rfl]
      omega
    have msg := fits.2.1
    have count : (BitVec.ofNat 64 s.message + 16#64).toNat = s.message + 16 := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (16#64).toNat = 16 by rfl]
      omega
    have cap : (BitVec.ofNat 64 s.capacity).toNat = s.capacity := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits.2.2]
    have sum : (BitVec.ofNat 64 n + 39#64 + (BitVec.ofNat 64 s.message + 16#64)).toNat =
        39+n+(s.message+16) := by rw [BitVec.toNat_add,header,count]; omega
    have flag : s.flag.toBitVec = 1#64 ↔ s.flag = 1 := UInt64.toBitVec_inj
    simp only [Option.map_some,flag,Sizes.check,Sizes.total]
    have sub (fits : 24 ≤ s.capacity) :
        (BitVec.ofNat 64 s.capacity - 24#64).toNat = s.capacity - 24 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,cap]; exact fits),cap]
      rfl
    simp only [BitVec.lt_def,header,cap,show (1280#64).toNat = 1280 by rfl,show (24#64).toNat = 24 by rfl]
    by_cases enough : 24 ≤ s.capacity
    · rw [sub enough]
      split <;> simp only [header,sum]
    · have small : s.capacity < 24 := by omega
      simp only [if_pos small]
      split <;> simp only [header,sum]


end Discv5.PacketEncode
