import ImportedProofs.Secp256k1PublicKey.ARM64.AffineGeometry
import ImportedProofs.Secp256k1PublicKey.ARM64.SiteGeometry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion_valid stackRegion_aligned)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointMul.ARM64 (Invocation SerialEffect view scopeAt view_reg value_view destination aligned_delta)
open Secp256k1PointAffine.ARM64 (WrapperEntry callImage callInput callOutput callStack fieldRecord exponentRecord)
open Secp256k1PointAffine (inverseExponent)

def affineExponent (base : Addr) : Region := ⟨base + 0x1c98#64, 32⟩

structure AffinePool (base : Addr) (s : State) : Prop where
  valid : (affineImageRegion base).Valid
  stackAway : (completeStack s).Disjoint (affineImageRegion base)
  baseAligned : (affineBase base).toNat % 8 = 0
  exponentValid : (affineExponent base).Valid
  exponentAway : (completeStack s).Disjoint (affineExponent base)
  exponentRead : Secp256k1PointAdd.ARM64.Readable (affineExponent base) s.mem
  exponentValue : (readLimbs s.mem (affineExponent base).base).value = inverseExponent

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem PreparedEntry.affineResources {base : Addr} {s decision : State} (entry : EntryMemory base s)
    (h : PreparedEntry base s) (pool : AffinePool base s) (d : Dispatched base s decision)
    (valid : validScalar (scalarOf s))
    {inv : Invocation (mulBase base)} (invCPU : inv.cpu = mulEntryView base (runDecoded prepareMul decision))
    {events restricted out} (computed : SerialEffect inv events restricted)
    (seen : restricted = view (scopeAt (mulBase base) (execute mulBranch (runDecoded prepareMul decision))) out)
    (frame : MulFrame base (runDecoded prepareMul decision) out)
    (pc : out.pc = base + 0xe0#64) (stack : out.sp = (runDecoded prepareMul decision).sp)
    (live : out.status = .Running) : WrapperEntry (enterAffine out) := by
  let a := enterAffine out
  have selected := h.site entry d valid
  have link := affine_entry_effect pc
  have geom := link.layout (stack.trans selected.sp)
  have validStack := stackRegion_valid s.sp 1312 h.available
  have stackSlice : callStack a = regionSlice (completeStack s) 608 320 := by
    rw [geom.stack, childStackSlice s (by decide : 320 ≤ 928)]
  have sourceSlice : callInput a = regionSlice (completeStack s) 1056 96 := by
    rw [geom.input, localSlice s (offset := 128) (size := 96) (by decide)]
  have outSlice : callOutput a = regionSlice (completeStack s) 1152 64 := by
    rw [geom.output, localSlice s (offset := 224) (size := 64) (by decide)]
  have sub {r : Region} {o n : Nat} (slice : r = regionSlice (completeStack s) o n)
      (fit : o + n ≤ 1312) : ∀ p, r.Contains p → (completeStack s).Contains p := by
    rw [slice]
    exact regionSlice_inside _ _ _ validStack fit
  have fit {r : Region} {o n : Nat} (slice : r = regionSlice (completeStack s) o n)
      (edges : o + n ≤ 1312) : r.Valid := by
    rw [slice]
    exact regionSlice_valid _ _ _ validStack edges
  have apart {r q : Region} {i j n m : Nat}
      (left : r = regionSlice (completeStack s) i n) (right : q = regionSlice (completeStack s) j m)
      (one : i + n ≤ j) (two : j + m ≤ 1312) : r.Disjoint q := by
    rw [left, right]
    exact regionSlices_disjoint _ _ _ _ _ validStack one two
  have read (p : Addr) (grant : s.mem.canRead p 1 = true) : a.mem.canRead p 1 = true := by
    rw [show a.mem = _ from link.memory]
    apply frame.read
    rw [selected.push]
    exact prepare_read d selected.effect grant
  have write (p : Addr) (grant : s.mem.canWrite p 1 = true) : a.mem.canWrite p 1 = true := by
    rw [show a.mem = _ from link.memory, frame.write, selected.push, prepare_write d selected.effect]
    exact grant
  have rd {r : Region} (valid : r.Valid) (inside : ∀ p, r.Contains p → (completeStack s).Contains p) :
      Crypto.AES128GCMAE.ARM64.Readable a.mem r := ⟨valid, fun p hit => read p (h.stackRead p (inside p hit))⟩
  have wr {r : Region} (valid : r.Valid) (inside : ∀ p, r.Contains p → (completeStack s).Contains p) :
      Crypto.AES128GCMAE.ARM64.Writable a.mem r :=
    ⟨rd valid inside, fun p hit => write p (h.stackWrite p (inside p hit))⟩
  have keep {r : Region} (away : (completeStack s).Disjoint r) : KeepsRegion a.mem s.mem r := by
    intro p inside
    rw [show a.mem = _ from link.memory]
    refine (frame.outside p (fun hit => away p ⟨selected.exclusive_inside h.available p hit, inside⟩)).trans ?_
    rw [selected.push]
    exact prepare_keeps_region entry d selected.effect r
      (disjoint_subsets away h.localInside (fun _ hp => hp))
      (disjoint_subsets away h.spillInside (fun _ hp => hp)) p inside
  have loaded (i : AffineImage) : (Secp256k1PointAffine.ARM64.images a.pc i).CodeLoaded a.mem := by
    rw [link.pc, link.memory]
    apply frame.code
    rw [selected.push]
    exact h.codeKept entry d selected.effect (.affine i)
  have align : a.sp.toNat % 16 = 0 := by
    rw [show a.sp = _ from link.stack, stack, selected.sp]
    exact stackRegion_aligned s.sp 384 entry.aligned (by decide) entry.available
  have available : 320 ≤ a.sp.toNat := by
    rw [show a.sp = _ from link.stack, stack, selected.sp, BitVec.toNat_sub]
    change 320 ≤ (2 ^ 64 - 384 + s.sp.toNat) % 2 ^ 64
    have bound := h.available
    have max := s.sp.isLt
    omega
  have aligned {off : Addr} (o : off.toNat % 8 = 0) : (a.sp + off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    omega
  have modulusKept := keep h.mulPool.modulusAway
  have exponentKept := keep pool.exponentAway
  have inputAt : (destination inv.cpu).base = (callInput a).base := by
    have dst : destination inv.cpu = destination (execute mulBranch (runDecoded prepareMul decision)) := by
      rw [invCPU, mulEntryView, destination, destination, view_reg]
    rw [dst, selected.childOutput, geom.input]
  have reduced := computed.output.reduced
  rw [seen] at reduced
  have exp : exponentRecord a = affineExponent base := geom.exponent
  refine {
    live := link.live.trans live
    wrapper := loaded .affine
    power := loaded .exponentiate
    multiplier := loaded .multiply
    codeValid := geom.image.symm ▸ pool.valid
    stack := wr (fit stackSlice (by decide)) (sub stackSlice (by decide))
    point := rd (fit sourceSlice (by decide)) (sub sourceSlice (by decide))
    output := wr (fit outSlice (by decide)) (sub outSlice (by decide))
    field := ?_
    exponent := ?_
    stackSize := available
    stackAligned := align
    xyAligned := ?_
    pointAligned := ?_
    baseAligned := link.pc.symm ▸ pool.baseAligned
    linkAligned := ?_
    stackPoint := apart stackSlice sourceSlice (by decide) (by decide)
    stackOutput := apart stackSlice outSlice (by decide) (by decide)
    stackCode := ?_
    outputPoint := ?_
    outputCode := ?_
    fieldValue := ?_
    n0Value := ?_
    montOne := ?_
    exponentValue := ?_
    xReduced := ?_
    yReduced := ?_
    zReduced := ?_
  }
  · rw [geom.field]
    exact ⟨h.mulPool.modulusValid, fun p hp => read p (h.mulPool.modulusRead p hp)⟩
  · rw [exp]
    exact ⟨pool.exponentValid, fun p hp => read p (pool.exponentRead p hp)⟩
  · rw [link.output, ← link.stack]
    exact aligned (off := 224) (by decide)
  · rw [link.input, ← link.stack]
    exact aligned (off := 128) (by decide)
  · rw [link.link]
    exact aligned_delta (Crypto.ARM64.Imported.codeLoaded_iff.mp (h.loadedImages .wrapper)).1 (by decide)
  · rw [geom.image]
    exact disjoint_subsets pool.stackAway (sub stackSlice (by decide)) (fun _ hp => hp)
  · exact fun p hp => apart sourceSlice outSlice (by decide) (by decide) p ⟨hp.2, hp.1⟩
  · rw [geom.image]
    exact disjoint_subsets pool.stackAway (sub outSlice (by decide)) (fun _ hp => hp)
  · rw [geom.field]
    have eq := modulusKept.limbs h.mulPool.modulusValid 0 (by change 32 ≤ 72; decide)
    simp only [BitVec.add_zero] at eq
    exact (congrArg Crypto.P256.ModAdd.Words.value eq).trans h.mulPool.modulusValue
  · rw [geom.field]
    exact congrArg BitVec.toNat ((modulusKept.word h.mulPool.modulusValid 32
      (by change 40 ≤ 72; decide)).trans h.mulPool.inverseValue)
  · rw [geom.field, modulusKept.limbs h.mulPool.modulusValid 40 (by change 72 ≤ 72; decide)]
    exact h.mulPool.oneValue
  · rw [exp]
    have eq := exponentKept.limbs pool.exponentValid 0 (by decide : 0 + 32 ≤ 32)
    simp only [BitVec.add_zero] at eq
    exact (congrArg Crypto.P256.ModAdd.Words.value eq).trans pool.exponentValue
  · rw [link.memory]
    change Secp256k1PointAdd.ARM64.ValueAt out.mem ((callInput a).base) < Secp256k1PointDouble.prime
    simpa only [inputAt, value_view] using reduced.x
  · rw [link.memory]
    change Secp256k1PointAdd.ARM64.ValueAt out.mem ((callInput a).base + 32#64) < Secp256k1PointDouble.prime
    simpa only [inputAt, value_view] using reduced.y
  · rw [link.memory]
    change Secp256k1PointAdd.ARM64.ValueAt out.mem ((callInput a).base + 64#64) < Secp256k1PointDouble.prime
    simpa only [inputAt, value_view] using reduced.z

end Discv5.Imported.Secp256k1PublicKey.ARM64
