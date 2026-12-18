import ImportedProofs.Secp256k1ECDH.RISCV64.MulFrame

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Secp256k1PointDouble (prime)
open Secp256k1PointMul.RISCV64 (modulus b3 fetchRegion imageRegion ValueAt)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

structure MulConstants (base : Addr) (s : CPU) : Prop where
  modulusValue : ValueAt s.mem (modulus base).base = prime
  inverseValue : (s.mem.read64 ((modulus base).base + 32#64)).toNat = 0xd838091dd2253531
  oneValue : ValueAt s.mem ((modulus base).base + 40#64) = 0x1000003d1
  b3Value : ValueAt s.mem (b3 base).base = 0x1500005025

structure MulPool (s : CPU) : Prop where
  codeValid : ∀ i, (fetchRegion (mulBase s.pc) i).Valid
  codeInside : ∀ i p, (fetchRegion (mulBase s.pc) i).Contains p → (linked s).Contains p
  outside : ∀ i, ¬ (imageRegion (mulBase s.pc) i).Contains (s.pc + 0x1cc#64)
  modulusValid : (modulus (mulBase s.pc)).Valid
  b3Valid : (b3 (mulBase s.pc)).Valid
  modulusAligned : (modulus (mulBase s.pc)).base.toNat % 8 = 0
  b3Aligned : (b3 (mulBase s.pc)).base.toNat % 8 = 0
  modulusInside : ∀ p, (modulus (mulBase s.pc)).Contains p → (linked s).Contains p
  b3Inside : ∀ p, (b3 (mulBase s.pc)).Contains p → (linked s).Contains p
  values : MulConstants (mulBase s.pc) s

theorem MulPool.keep {s t : CPU} (pool : MulPool s) (h : Entry s)
    (frame : StackFrame s t) : MulConstants (mulBase s.pc) t := by
  have m : (stack s).Disjoint (modulus (mulBase s.pc)) :=
    fun p hit => h.stackImage p ⟨hit.1, pool.modulusInside p hit.2⟩
  have b : (stack s).Disjoint (b3 (mulBase s.pc)) :=
    fun p hit => h.stackImage p ⟨hit.1, pool.b3Inside p hit.2⟩
  have same := frame.value pool.modulusValid m 0 (by change 32 ≤ 72; decide)
  have triple := frame.value pool.b3Valid b 0 (by change 32 ≤ 32; decide)
  simp only [BitVec.add_zero] at same triple
  have inv := frame.word pool.modulusValid m 32 (by change 40 ≤ 72; decide)
  exact ⟨same.trans pool.values.modulusValue, (congrArg BitVec.toNat inv).trans pool.values.inverseValue,
    (frame.value pool.modulusValid m 40 (by change 72 ≤ 72; decide)).trans pool.values.oneValue,
    triple.trans pool.values.b3Value⟩

theorem Entry.substack {s : CPU} (h : Entry s) {r : Region} {off n : Nat}
    (slice : r = Crypto.HMACSHA256.regionSlice (stack s) off n) (fits : off + n ≤ 1392) :
    ∀ p, r.Contains p → (stack s).Contains p := by
  rw [slice]
  exact regionSlice_inside _ _ _ h.stackRead.extent fits

theorem Entry.separate {s : CPU} (h : Entry s) {r q : Region} {off n pos len : Nat}
    (left : r = Crypto.HMACSHA256.regionSlice (stack s) off n)
    (right : q = Crypto.HMACSHA256.regionSlice (stack s) pos len)
    (ends : off + n ≤ pos) (fits : pos + len ≤ 1392) : r.Disjoint q := by
  rw [left, right]
  exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent ends fits

theorem Entry.stackAway {s : CPU} (h : Entry s) {r q : Region}
    (inside : ∀ p, r.Contains p → (stack s).Contains p)
    (external : ∀ p, q.Contains p → (linked s).Contains p) : r.Disjoint q :=
  fun p hit => h.stackImage p ⟨inside p hit.1, external p hit.2⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
