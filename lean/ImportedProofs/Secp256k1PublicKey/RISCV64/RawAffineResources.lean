import ImportedProofs.Secp256k1PublicKey.RISCV64.RawMulResources

set_option maxRecDepth 15000

set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint disjoint_subsets stackRegion)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.Keccak256 (byteLength)
open Secp256k1PointDouble (prime)
open Secp256k1PointAffine.RISCV64 (Image WrapperEntry codeRegion callImage callStack callInput callOutput
  fieldRecord exponentRecord)
open Secp256k1PointAffine (inverseExponent)

def affineImage (base : Addr) : Region := ⟨affineBase base, 0x918⟩
def affineField (base : Addr) := regionSlice (affineImage base) Secp256k1PointAffine.RISCV64.modulusOffset 72
def affineExponent (base : Addr) := regionSlice (affineImage base) Secp256k1PointAffine.RISCV64.exponentOffset 32

structure AffinePool (base : Addr) (s : CPU) : Prop where
  code : Loaded (affineFamily base) s.mem
  codeRegionValid : ∀ i, (codeRegion (affineBase base) i).Valid
  codeRegionAway : ∀ i, (fullStack s).Disjoint (codeRegion (affineBase base) i)
  codeExec : ∀ i, s.mem.canExec (codeRegion (affineBase base) i).base (codeRegion (affineBase base) i).bytes = true
  codeAligned : (affineBase base).toNat % 2 = 0
  imageValid : (affineImage base).Valid
  imageAway : (fullStack s).Disjoint (affineImage base)
  field : Readable s.mem (affineField base)
  exponent : Readable s.mem (affineExponent base)
  fieldAway : (fullStack s).Disjoint (affineField base)
  exponentAway : (fullStack s).Disjoint (affineExponent base)
  fieldValue : (readLimbs s.mem (affineField base).base).value = prime
  n0Value : (s.mem.read64 ((affineField base).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs s.mem ((affineField base).base + 40#64)).value = 0x1000003d1
  exponentValue : (readLimbs s.mem (affineExponent base).base).value = inverseExponent

theorem mul_return_stack {base : Addr} {s t : CPU} (h : MultiplyResources base s)
    (r : ActualMulReturned (mulEntry s) t) : t.reg 2 = s.reg 2 - 400#64 := r.sp.trans h.stack

theorem mul_return_pc {base : Addr} {s t : CPU} (h : MultiplyResources base s)
    (r : ActualMulReturned (mulEntry s) t) : t.pc = base + 0x218#64 := r.pc.trans h.continuation

theorem mul_stack_slice {base : Addr} {s : CPU} (h : MultiplyResources base s) :
    Secp256k1PointMul.RISCV64.stack (mulEntry s) = regionSlice (fullStack s) 0 992 := by
  unfold Secp256k1PointMul.RISCV64.stack Secp256k1PointMul.RISCV64.privateBytes regionSlice fullStack
  rw [h.stack]
  apply congrArg (fun a => Region.mk a 992)
  bv_omega

theorem mul_output_slice {base : Addr} {s : CPU} (h : MultiplyResources base s) :
    Secp256k1PointMul.RISCV64.destination (mulEntry s) = regionSlice (fullStack s) 1120 96 := by
  unfold Secp256k1PointMul.RISCV64.destination regionSlice fullStack
  rw [h.output,h.stack]
  apply congrArg (fun a => Region.mk a 96)
  bv_omega

theorem multiply_progress {base : Addr} {s t : CPU} {events : List (List Access)}
    (stk : StackResources s) (h : MultiplyResources base s)
    (ran : Replay (mulFamily base) (mulEntry s) events t) (r : ActualMulReturned (mulEntry s) t) :
    MemoryProgress s t := by
  apply h.progress.after_replay ran
  intro p away
  exact r.frame p (fun hit => away (contains_sub stk (mul_stack_slice h) (by decide : 0 + 992 ≤ 1392) _ hit))
    (fun hit => away (contains_sub stk (mul_output_slice h) (by decide : 1120 + 96 ≤ 1392) _ hit))

theorem affine_progress {base : Addr} {s t : CPU} {events : List (List Access)}
    (stk : StackResources s) (h : MultiplyResources base s)
    (ran : Replay (mulFamily base) (mulEntry s) events t) (r : ActualMulReturned (mulEntry s) t) :
    MemoryProgress s (enterAffine t) := by
  have old := multiply_progress stk h ran r
  have mem := (affine_entry_effect (mul_return_pc h r)).2.2.2.2.2
  refine ⟨fun p away => ?_, fun a ok => ?_, fun p => ?_⟩
  · exact (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) mem).trans (old.frame p away)
  · exact (congrArg a.permitted mem).trans (old.grants a ok)
  · exact (congrArg (fun m : Crypto.RISCV64.Memory => m.perm p) mem).trans (old.perms p)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem admit_affine {base : Addr} {s t : CPU} {events : List (List Access)}
    (entry : EntryGrants base s) (h : MultiplyResources base s) (pool : AffinePool base s)
    (ran : Replay (mulFamily base) (mulEntry s) events t) (mulResult : ActualMulReturned (mulEntry s) t) :
    WrapperEntry (enterAffine t) := by
  let q := enterAffine t
  obtain ⟨pc, link, sp, dst, src, mem⟩ := affine_entry_effect (mul_return_pc h mulResult)
  have initialStack := mul_return_stack h mulResult
  have spAt : q.reg 2 = s.reg 2 - 400#64 := sp.trans initialStack
  have moved := affine_progress entry.stack h ran mulResult
  have inputAt : callInput q = Secp256k1PointMul.RISCV64.destination (mulEntry s) := by
    unfold callInput Secp256k1PointMul.RISCV64.destination
    rw [src,h.output,initialStack,h.stack]
  have stackSlice : callStack q = regionSlice (fullStack s) 608 384 := by
    unfold callStack stackRegion regionSlice fullStack
    rw [spAt]
    apply congrArg (fun a => Region.mk a 384)
    bv_omega
  have outputSlice : callOutput q = regionSlice (fullStack s) 1216 64 := by
    unfold callOutput regionSlice fullStack
    rw [dst,initialStack]
    apply congrArg (fun a => Region.mk a 64)
    bv_omega
  have inputSlice := inputAt.trans (mul_output_slice h)
  have image : callImage q = affineImage base := by simp only [callImage, affineImage, show q.pc = affineBase base from pc]
  have field : fieldRecord q = affineField base := congrArg (fun r => regionSlice r _ _) image
  have exponent : exponentRecord q = affineExponent base := congrArg (fun r => regionSlice r _ _) image
  have incl {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1392) := contains_sub entry.stack slice fit
  have read {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1392) (aligned : off % 8 = 0) : Readable q.mem r :=
    slice.symm ▸ moved.readable (entry.stack.subRead fit aligned)
  have write {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1392) (aligned : off % 8 = 0) : Writable q.mem r :=
    slice.symm ▸ moved.writable (entry.stack.subWrite fit aligned)
  have sep {r v : Region} {off n i m : Nat} (a : r = regionSlice (fullStack s) off n)
      (b : v = regionSlice (fullStack s) i m) (disjoint : off + n ≤ i) (fit : i + m ≤ 1392) :
      r.Disjoint v := a.symm ▸ b.symm ▸ regionSlices_disjoint _ _ _ _ _ entry.stack.valid disjoint fit
  have code : Loaded (affineFamily base) q.mem := by
    apply moved.code (affineFamily base) pool.code
    · intro im
      have extent := pool.codeRegionValid im
      change (codeRegion (affineBase base) im).base.toNat + byteLength ((affineFamily base).bytes im) ≤ 2 ^ 64
      change (codeRegion (affineBase base) im).base.toNat + (byteLength ((affineFamily base).bytes im) + 2) ≤ 2 ^ 64 at extent
      omega
    · intro im p h
      exact pool.codeRegionAway im p ⟨h.1,h.2.1,by
        have limit := h.2.2
        change p.toNat < (codeRegion (affineBase base) im).base.toNat + byteLength ((affineFamily base).bytes im) at limit
        change p.toNat < (codeRegion (affineBase base) im).base.toNat + (byteLength ((affineFamily base).bytes im) + 2)
        omega⟩
  refine {
    image := pc.symm ▸ code
    imageValid := image.symm ▸ pool.imageValid
    codeExecutable := fun i => pc.symm ▸ moved.exec (pool.codeExec i)
    codeAligned := pc.symm ▸ pool.codeAligned
    stackRead := read stackSlice (by decide) (by decide)
    stackWrite := write stackSlice (by decide) (by decide)
    outputRead := read outputSlice (by decide) (by decide)
    outputWrite := write outputSlice (by decide) (by decide)
    input := read inputSlice (by decide) (by decide)
    field := field.symm ▸ moved.readable pool.field
    exponent := exponent.symm ▸ moved.readable pool.exponent
    stackSize := ?_
    stackAlignment := ?_
    returnAligned := ?_
    stackPoint := sep stackSlice inputSlice (by decide) (by decide)
    stackOutput := sep stackSlice outputSlice (by decide) (by decide)
    stackCode := image.symm ▸ disjoint_subsets pool.imageAway (incl stackSlice (by decide)) (fun _ h => h)
    outputPoint := fun a h => sep inputSlice outputSlice (by decide) (by decide) a h.symm
    outputCode := image.symm ▸ disjoint_subsets pool.imageAway (incl outputSlice (by decide)) (fun _ h => h)
    fieldValue := ?_
    n0Value := ?_
    montOne := ?_
    exponentValue := ?_
    xReduced := by rw [show q.mem = t.mem from mem, inputAt]; exact mulResult.reduced.x
    yReduced := by rw [show q.mem = t.mem from mem, inputAt]; exact mulResult.reduced.y
    zReduced := by rw [show q.mem = t.mem from mem, inputAt]; exact mulResult.reduced.z }
  · rw [spAt, BitVec.toNat_sub_of_le (by change 400 ≤ (s.reg 2).toNat; have := entry.stack.size; omega)]
    change 384 ≤ (s.reg 2).toNat - 400
    have := entry.stack.size
    omega
  · rw [spAt, BitVec.toNat_sub]
    change ((2 ^ 64 - 400 + (s.reg 2).toNat) % 2 ^ 64) % 16 = 0
    have := entry.stack.aligned
    omega
  · rw [link, BitVec.toNat_add]
    change ((base.toNat + 544) % 2 ^ 64) % 2 = 0
    have := entry.text.aligned
    omega
  · rw [field]
    have e := moved.limbs pool.field.extent pool.fieldAway 0 (by change 32 ≤ 72; decide)
    rw [BitVec.add_zero] at e
    rw [e]; exact pool.fieldValue
  · rw [field, moved.word pool.field.extent pool.fieldAway 32 (by change 32 + 8 ≤ 72; decide)]
    exact pool.n0Value
  · rw [field, moved.limbs pool.field.extent pool.fieldAway 40 (by change 40 + 32 ≤ 72; decide)]
    exact pool.montOne
  · rw [exponent]
    have e := moved.limbs pool.exponent.extent pool.exponentAway 0 (by change 32 ≤ 32; decide)
    rw [BitVec.add_zero] at e
    rw [e]; exact pool.exponentValue

end Discv5.Imported.Secp256k1PublicKey.RISCV64
