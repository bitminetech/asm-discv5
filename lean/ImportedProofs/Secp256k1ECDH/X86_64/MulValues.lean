import ImportedProofs.Secp256k1ECDH.X86_64.PrepareGrant
import ImportedProofs.Secp256k1PointMul.X86_64.Geometry
import Proofs.Discv5DeriveKeysArithmetic

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Secp256k1PointMul.X86_64 (scalarAt ValueAt)
open X86
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (byteView byteView_read64 byteView_read)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)

private theorem writes_word (m : Mem) (base : Val) (v : Nat → Val) (n i : Nat)
    (index : i < n) (extent : 8 * n < 2 ^ 64) :
    (writes m base v n).readSize .q (base + BitVec.ofNat 64 (8 * i)) = v i := by
  rw [byteView_read64, writes_byteView]
  exact writeWords_word _ _ _ _ _ index extent

theorem writes_outside (m : Mem) (r : Region) (extent : r.Valid) (n : Nat) (v : Nat → Val)
    (fit : 8 * n ≤ r.bytes) (p : Val) (outside : ¬r.Contains p) :
    (writes m r.base v n).read p = m.read p := by
  have same := writeWords_outside (byteView m) r.base v n p
    (fit.trans (caller_outside_delta r extent p outside))
  rw [← writes_byteView] at same
  simpa only [byteView_read] using read8_of_cell p same

theorem qword_agreement {m n : Mem} (p : Val)
    (same : ∀ i < 8, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    m.readSize .q p = n.readSize .q p :=
  Mem.readN_congr _ _ _ 8 same

theorem limbs_agreement {m n : Mem} (p : Val)
    (same : ∀ i < 32, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    readLimbs m p = readLimbs n p := by
  have word (off : Nat) (valid : off + 8 ≤ 32) : m.readSize .q (p + BitVec.ofNat 64 off) =
      n.readSize .q (p + BitVec.ofNat 64 off) := by
    apply qword_agreement
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by omega)
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  simp only [readLimbs, low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

private theorem read_written (m : Mem) (base : Val) (v : Nat → Val) (n off : Nat)
    (number : off + 4 ≤ n) (extent : 8 * n < 2 ^ 64) :
    readLimbs (writes m base v n) (base + BitVec.ofNat 64 (8 * off)) =
      ⟨v off, v (off + 1), v (off + 2), v (off + 3)⟩ := by
  simp only [readLimbs, BitVec.add_assoc, ← BitVec.ofNat_add]
  have first := writes_word m base v n off (by omega) extent
  have second := writes_word m base v n (off + 1) (by omega) extent
  have third := writes_word m base v n (off + 2) (by omega) extent
  have fourth := writes_word m base v n (off + 3) (by omega) extent
  rw [Nat.mul_add] at second third fourth
  rw [first, second, third, fourth]


set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem key_slot {s u : Cpu} (state : Validated s u) :
    (regionSlice (stack s) 1112 32).base = u.regs.get .rsp + 192#64 := by
  rw [state.sp]
  unfold regionSlice stack Crypto.HMACSHA256.stackRegion
  bv_omega

theorem point_slot {s u : Cpu} (state : Validated s u) :
    (regionSlice (stack s) 920 96).base = u.regs.get .rsp := by
  rw [state.sp]
  unfold regionSlice stack Crypto.HMACSHA256.stackRegion
  bv_omega

theorem prepare_outside {s u t : Cpu} {a : Authority} (h : Entry s a) (state : Validated s u)
    (call : MulCall s.rip u t)
    (p : Val) (away : ¬ (regionSlice (stack s) 1112 32).Contains p)
    (slot : ¬ (regionSlice (stack s) 912 8).Contains p) :
    t.mem.read p = u.mem.read p := by
  have valid := regionSlice_valid (stack s) 1112 32 h.stackRead.extent
    (by change 1112 + 32 ≤ 1264; decide)
  rw [call.memory]
  have validLink := regionSlice_valid (stack s) 912 8 h.stackRead.extent (by change 912 + 8 ≤ 1264; decide)
  have farLink := caller_outside_delta _ validLink p slot
  have address : (regionSlice (stack s) 912 8).base = u.regs.get .rsp - 8#64 := by
    rw [state.sp]
    unfold regionSlice stack Crypto.HMACSHA256.stackRegion
    bv_omega
  rw [address] at farLink
  refine (store64_outside (keyed u) _ _ _ farLink).trans ?_
  unfold keyed
  rw [← key_slot state]
  exact writes_outside _ _ valid 4 _ (by change 32 ≤ 32; decide) p away

theorem captured_point {s u t : Cpu} {a : Authority} (h : Entry s a) (state : Validated s u)
    (call : MulCall s.rip u t)
    (off : Nat) (fits : off + 32 ≤ 96) :
    readLimbs t.mem (t.regs.get .rdx + BitVec.ofNat 64 off) =
      readLimbs u.mem (u.regs.get .rsp + BitVec.ofNat 64 off) := by
  have parent := h.stackRead.extent
  have valid := regionSlice_valid (stack s) 920 96 parent (by change 920 + 96 ≤ 1264; decide)
  have same (p : Val) (hit : (regionSlice (stack s) 920 96).Contains p) :
      t.mem.read p = u.mem.read p := by
    apply prepare_outside h state call
    · exact fun key => regionSlices_disjoint _ _ _ _ _ parent (by decide)
        (by change 1112 + 32 ≤ 1264; decide) p ⟨hit, key⟩
    · exact fun slot => regionSlices_disjoint _ _ _ _ _ parent (by decide)
        (by change 920 + 96 ≤ 1264; decide) p ⟨slot, hit⟩
  rw [call.source, ← point_slot state]
  exact read_limbs_of_agreement _ _ (regionSlice _ off 32)
    (regionSlice_valid _ _ _ valid fits) (by change 32 ≤ 32; decide)
    (fun p hit => same p (regionSlice_inside _ _ _ valid fits p hit))

theorem value_read (m : Mem) (p : Val) : ValueAt m p = (readLimbs m p).value := by
  change (Crypto.P256.ModAdd.X86_64.readLimbs m p).value = _
  simp [readLimbs, Crypto.P256.ModAdd.X86_64.readLimbs, byteView_read64]

theorem captured_key {s u t : Cpu} (state : Validated s u)
    (call : MulCall s.rip u t) : scalarAt t = (scalarWords s).value := by
  change ValueAt t.mem (t.regs.get .rsi) = _
  rw [value_read]
  rw [call.scalar, call.memory, ← state.key]
  let sp := u.regs.get .rsp
  have same : readLimbs ((keyed u).writeSize .q (sp - 8#64) (s.rip + 0xc0#64)) (sp + 192#64) =
      readLimbs (keyed u) (sp + 192#64) := by
    apply limbs_agreement
    intro i hi
    apply store64_outside
    have d : sp + 192#64 + BitVec.ofNat 64 i - (sp - 8#64) = BitVec.ofNat 64 (200 + i) := by
      rw [BitVec.ofNat_add]
      bv_omega
    rw [d, BitVec.toNat_ofNat]
    omega
  rw [same]
  let f : Nat → Val := fun i => (#[u.regs.get .r8, u.regs.get .r9, u.regs.get .r10, u.regs.get .r11])[i]!
  have stored := read_written u.mem (sp + 192#64) f 4 0 (by decide) (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at stored
  exact congrArg Words.value stored

end Discv5.Imported.Secp256k1ECDH.X86_64
