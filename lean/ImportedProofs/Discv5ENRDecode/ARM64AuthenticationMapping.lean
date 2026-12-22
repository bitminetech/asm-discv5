import Proofs.AES128GCMAE.ARMContract
import Proofs.HMACSHA256.RegionSlice
import ImportedProofs.Discv5ENRDecode.ARM64PairMemory
import ImportedProofs.Discv5ENRDecode.ARM64CryptoObservedReplay

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets stackRegion)
open Crypto.ARM64.Imported (codeLoaded_iff)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192

/-- Mapped memory grants for a temporary region. Its original cells may be lazy. -/
structure MutableMapping (m : Memory) (r : Region) : Prop where
  valid : r.Valid
  read : ∀ a, r.Contains a → (m.perm a).r = true
  write : ∀ a, r.Contains a → m.canWrite a 1 = true

theorem MutableMapping.ofPerm {m n : Memory} {r : Region}
    (grant : MutableMapping m r) (same : ∀ a, n.perm a = m.perm a) : MutableMapping n r :=
  ⟨grant.valid, fun a h => by rw [same]; exact grant.read a h,
    fun a h => (canWrite_ofSamePerm same a 1).trans (grant.write a h)⟩

theorem MutableMapping.slice {m : Memory} {r : Region} (grant : MutableMapping m r)
    {off len : Nat} (fits : off + len ≤ r.bytes) : MutableMapping m (regionSlice r off len) :=
  ⟨regionSlice_valid r off len grant.valid fits,
    fun a h => grant.read a (regionSlice_inside r off len grant.valid fits a h),
    fun a h => grant.write a (regionSlice_inside r off len grant.valid fits a h)⟩

theorem Readable.slice {m : Memory} {r : Region} (grant : Readable m r)
    {off len : Nat} (fits : off + len ≤ r.bytes) : Readable m (regionSlice r off len) :=
  ⟨regionSlice_valid r off len grant.valid fits,
    fun a h => grant.bytes a (regionSlice_inside r off len grant.valid fits a h)⟩

def markMutable (r q : Region) (a : BitVec 64) : Bool :=
  decide (r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.bytes ∨
    q.base.toNat ≤ a.toNat ∧ a.toNat < q.base.toNat + q.bytes)

theorem markMutable_true {r q : Region} {a : BitVec 64} :
    markMutable r q a = true ↔ r.Contains a ∨ q.Contains a := by
  simp only [markMutable, decide_eq_true_eq, Region.Contains]

theorem markMutable_clear {r q : Region} {a : BitVec 64}
    (first : ¬ r.Contains a) (second : ¬ q.Contains a) : markMutable r q a = false := by
  cases eq : markMutable r q a
  · rfl
  · exact False.elim ((markMutable_true.mp eq).elim first second)

theorem MutableMapping.staged {m : Memory} {r : Region} {paint : BitVec 64 → Bool}
    (mapped : MutableMapping m r) (marked : ∀ a, r.Contains a → paint a = true) :
    Writable (eagerOn paint m) r := by
  refine ⟨⟨mapped.valid, ?_⟩, fun a h => (eagerOn_canWrite _ _ _ _).trans (mapped.write a h)⟩
  intro a h
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, mapped.read a h,
    eagerOn_marked paint m (marked a h)]

theorem Readable.staged {m : Memory} {r : Region} {paint : BitVec 64 → Bool}
    (grant : Readable m r) (clear : ∀ a, r.Contains a → paint a = false) :
    Readable (eagerOn paint m) r :=
  ⟨grant.valid, fun a h => (Discv5.ENREndpoint.ARM64.canRead_same _ _
    (fun i hi => by
      have : i = 0 := by omega
      subst i
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        (eagerOn_cells (m := m) (.inl (clear a h))))).trans (grant.bytes a h)⟩

theorem codeLoaded_staged {prog : Program} {m : Memory} {paint : BitVec 64 → Bool}
    (code : prog.CodeLoaded m)
    (clear : ∀ i < prog.code.length, paint (prog.base + BitVec.ofNat 64 i) = false) :
    prog.CodeLoaded (eagerOn paint m) := by
  obtain ⟨align, valid, checked⟩ := codeLoaded_iff.mp code
  refine codeLoaded_iff.mpr ⟨align, valid, fun i hi => ?_⟩
  have same := eagerOn_cells (m := m) (.inl (clear i hi))
  simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same] using checked i hi

theorem callerStack_slice {sp : BitVec 64} {stack : Region} {width : Nat}
    (stackPointer : sp = stack.base + 1856#64) (fits : width ≤ 1856) :
    stackRegion sp width = regionSlice stack (1856 - width) width := by
  unfold stackRegion regionSlice
  have delta : (1856#64) - BitVec.ofNat 64 width = BitVec.ofNat 64 (1856 - width) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1856#64).toNat = 1856 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : width < 2^64), Nat.mod_eq_of_lt (by omega : 1856 - width < 2^64)]
    omega
  rw [stackPointer, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, delta]

theorem callerStack_room {sp : BitVec 64} {stack : Region}
    (valid : stack.Valid) (size : stack.bytes = 1968)
    (stackPointer : sp = stack.base + 1856#64) :
    1856 ≤ sp.toNat := by
  change stack.base.toNat + stack.bytes ≤ 2^64 at valid
  rw [stackPointer, BitVec.toNat_add_of_lt (by change stack.base.toNat + 1856 < 2^64; omega)]
  change 1856 ≤ stack.base.toNat + 1856
  omega

end Discv5.ENRDecode.ARM64
