import ImportedProofs.Secp256k1Sign.WhoEmptyMemoryX86_64

namespace Discv5.OnWhoareyou.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Discv5.Baseline (Address Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5800000

theorem canonical_low (q : Address) (h : q.toNat < 2^47) : canonical q = true := by
  have z : q >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h
  rw [canonical,z]
  decide

theorem away (q : Address) (h : q.toNat < 526336 ∨ 1048576 ≤ q.toNat) :
    48 ≤ (q - savedBase cpu).toNat ∧ ∀ k < 8, q ≠ cpu.regs.rsp - 64 + BitVec.ofNat 64 k := by
  constructor
  · change 48 ≤ (q - 917528#64).toNat
    rw [BitVec.toNat_sub,show (917528#64).toNat = 917528 from rfl]
    rcases h with lo | hi
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show 2^64 - 917528 + q.toNat = (q.toNat - 917528) + 2^64 by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      omega
  · intro k hk eq
    change q = 917512#64 + BitVec.ofNat 64 k at eq
    rw [eq,index (by omega)] at h
    omega

theorem kept (q : Address) (h : q.toNat < 526336 ∨ 1048576 ≤ q.toNat) :
    entered.mem.read q = ram.read q := by
  have off := away q h
  rw [shape.2.2.2.2.2.1,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  · rw [← frame_saved_memory .entry]
    exact frame_saved_outside .entry cpu _ off.1
  · exact off.2

theorem initial (q : Address) (h : q.toNat < 526336) :
    entered.mem.read q = (Empty.input .x86_64).mem.read8 q :=
  (kept q (.inl h)).trans (data q h)

theorem read_text (q : Address) (h : 1048576 ≤ q.toNat) (present : q ∈ locations) :
    entered.mem.read q = contents q :=
  (kept q (.inr h)).trans (stored q (.inl present))

theorem image : Installed .linuxNode Empty.code cpu.rip cpu := by
  have size : (bytes .linuxNode).length = 608 := by decide +kernel
  have addr (j : Nat) (hj : j < 608) :
      (cpu.rip + BitVec.ofNat 64 j).toNat = 2097152 + j := index (b := 2097152) (by omega)
  refine ⟨by rw [size]; decide +kernel,?_,?_⟩
  · intro j hj
    rw [size] at hj
    have mem : cpu.rip + BitVec.ofNat 64 j ∈ locations :=
      List.mem_append.mpr (.inr (inside hj))
    change ram.read _ = _
    rw [stored _ (.inl mem),contents,addr j hj,if_pos (by omega),Nat.add_sub_cancel_left]
  · intro j hj
    rw [size] at hj
    refine ⟨canonical_low _ ?_,?_⟩
    · rw [addr j hj]; omega
    · unfold Empty.code
      rw [addr j hj]; omega

end Discv5.OnWhoareyou.X86_64.Example
