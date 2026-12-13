import ImportedProofs.Secp256k1PublicKey.X86_64.MulResources

set_option maxRecDepth 12000

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint disjoint_subsets)
open Crypto.X86_64 (counter_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Secp256k1PointMul.X86_64 (Invocation CallableResult stack destination modulus)
open Secp256k1PointAffine.X86_64 (WrapperEntry callStack callInput callOutput callReturn callImage fieldRecord exponentRecord)
open Crypto.P256.ModMul.X86_64 (readLimbs)

abbrev AffineImage := Secp256k1PointAffine.X86_64.Image

def affineRegion (base : Val) : Region := ⟨affineBase base, 0x798⟩
def affineExponent (base : Val) : Region := ⟨base + 0x25f8#64, 32⟩

structure AffinePool (base : Val) (s : Cpu) (a : Authority) : Prop where
  image : ∀ i : AffineImage, let f := Secp256k1PointAffine.X86_64.familyAt (affineBase base)
    loaded (f.bytes i) (f.address i) s
  code : ∀ i : AffineImage, let f := Secp256k1PointAffine.X86_64.familyAt (affineBase base)
    CodeAuthority (f.bytes i) (f.address i) a
  textValid : ∀ i : AffineImage, let f := Secp256k1PointAffine.X86_64.familyAt (affineBase base)
    (⟨f.address i, Crypto.Keccak256.byteLength (f.bytes i)⟩ : Region).Valid
  textAway : ∀ i : AffineImage, let f := Secp256k1PointAffine.X86_64.familyAt (affineBase base)
    (fullStack s).Disjoint ⟨f.address i, Crypto.Keccak256.byteLength (f.bytes i)⟩
  imageValid : (affineRegion base).Valid
  imageAway : (fullStack s).Disjoint (affineRegion base)
  exponentValid : (affineExponent base).Valid
  exponentRead : Readable a (affineExponent base)
  exponentAway : (fullStack s).Disjoint (affineExponent base)
  exponentValue : (readLimbs s.mem (affineExponent base).base).value = Secp256k1PointAffine.inverseExponent
  target : canonical (affineBase base) = true
  continuation : canonical (base + 0x128#64) = true

private theorem args_grants (a : Authority) (s : Cpu) : DataGrants a affineArguments s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem mul_args_grants (a : Authority) (s : Cpu) : DataGrants a mulArguments s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem admit_affine {base : Val} {a : Authority} {s prepared site out : Cpu}
    (entry : EntryResources base s a) (res : StackResources s a)
    (pool : AffinePool base s a) (field : MulPool base s a) (data : PreparedInputs s prepared)
    (mem : site.mem = prepared.mem)
    (sp : site.regs.get .rsp = s.regs.get .rsp - 344#64)
    (dst : site.regs.get .rdi = site.regs.get .rsp + 128#64)
    (mul : Secp256k1PointMul.X86_64.CallEffect (mulBase base) (base + 0x113#64) site (step mulBranch site))
    {inv : Invocation (mulBase base)} (cpu : inv.cpu = step mulBranch site)
    (computed : CallableResult inv out)
    (wrapperValid : (text base .wrapper).Valid)
    (wrapperAway : (fullStack s).Disjoint (text base .wrapper)) :
    DataGrants a affineArguments out ∧ CallSite base a (affineSite out) ∧ WrapperEntry (enterAffine out) a := by
  let u := affineSite out
  let q := enterAffine out
  have mPC : out.rip = base + 0x113#64 := by rw [computed.returned.pc, cpu, mul.returned]
  have mSP : out.regs.get .rsp = site.regs.get .rsp := by
    rw [computed.returned.stack, cpu, mul.rsp, BitVec.sub_add_cancel]
  have ml := computed.returned.live
  have args := affine_arguments out ml
  have uPC : u.rip = base + BitVec.ofNat 64 affineCall := by
    rw [show u.rip = _ from args.pc, mPC]
    simp [affineCall, BitVec.add_assoc]
  have ul : u.ms = none := args.live.trans ml
  have link := affine_branch_effect ul uPC pool.target
  have uStack : u.regs.get .rsp = s.regs.get .rsp - 344#64 := args.stack.trans (mSP.trans sp)
  have qStack : q.regs.get .rsp = s.regs.get .rsp - 352#64 := by
    rw [show q.regs.get .rsp = _ from link.rsp, uStack]
    bv_omega
  have qOutput : q.regs.get .rdi = s.regs.get .rsp - 344#64 + 224#64 :=
    (link.retained .rdi (by decide)).trans (args.dst.trans (congrArg (· + 224#64) (mSP.trans sp)))
  have qInput : q.regs.get .rsi = s.regs.get .rsp - 344#64 + 128#64 :=
    (link.retained .rsi (by decide)).trans (args.input.trans (congrArg (· + 128#64) (mSP.trans sp)))
  have qPC : q.rip = affineBase base := link.pc
  have sliceStack : callStack q = regionSlice (fullStack s) 608 304 := by
    unfold callStack Crypto.HMACSHA256.stackRegion regionSlice fullStack
    rw [qStack]
    congr 1
    bv_omega
  have sliceReturn : callReturn q = regionSlice (fullStack s) 912 8 := by
    unfold callReturn regionSlice fullStack
    rw [qStack]
    congr 1
    bv_omega
  have sliceInput : callInput q = regionSlice (fullStack s) 1048 96 := by
    unfold callInput regionSlice fullStack
    rw [qInput]
    congr 1
    bv_omega
  have sliceOutput : callOutput q = regionSlice (fullStack s) 1144 64 := by
    unfold callOutput regionSlice fullStack
    rw [qOutput]
    congr 1
    bv_omega
  have mSlice : stack inv.cpu = regionSlice (fullStack s) 0 912 := by
    unfold stack Secp256k1PointMul.X86_64.privateBytes regionSlice fullStack
    rw [cpu, mul.rsp, sp]
    congr 1
    bv_omega
  have mDest : destination inv.cpu = callInput q := by
    unfold destination callInput
    rw [cpu, mul.retained .rdi (by decide), dst, sp, qInput]
  have fieldEq : fieldRecord q = modulus (mulBase base) := by
    simp [fieldRecord, callImage, regionSlice, modulus, affineBase, mulBase, qPC, affineOffset, mulOffset,
      Secp256k1PointAffine.X86_64.modulusOffset, Secp256k1PointMul.X86_64.modulusOffset, BitVec.add_assoc]
  have expEq : exponentRecord q = affineExponent base := by
    simp [exponentRecord, callImage, affineExponent, regionSlice, affineBase, qPC, affineOffset,
      Secp256k1PointAffine.X86_64.exponentOffset, BitVec.add_assoc]
  have imageEq : callImage q = affineRegion base := by rw [callImage, qPC]; rfl
  have extent {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1264) : r.Valid := slice.symm ▸ regionSlice_valid _ _ _ res.valid fit
  have subset {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1264) : ∀ p, r.Contains p → (fullStack s).Contains p := slice.symm ▸ res.inside fit
  have sep {r z : Region} {off n j m : Nat} (rS : r = regionSlice (fullStack s) off n)
      (zS : z = regionSlice (fullStack s) j m) (apart : off + n ≤ j) (fit : j + m ≤ 1264) : r.Disjoint z :=
    rS.symm ▸ zS.symm ▸ regionSlices_disjoint _ _ _ _ _ res.valid apart fit
  have rd {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1264) : Crypto.P256.ModPow.X86_64.Readable r a :=
    ⟨extent slice fit, fun p hit => res.read p (subset slice fit p hit)⟩
  have wr {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1264) : Crypto.P256.ModPow.X86_64.Writable r a :=
    ⟨extent slice fit, fun p hit => res.write p (subset slice fit p hit)⟩
  have linkExtent := extent sliceReturn (by decide)
  have slotEquality : site.regs.get .rsp - 8#64 = q.regs.get .rsp := by
    rw [qStack, sp]
    bv_omega
  have atQ (p : Val) (away : ¬ (callReturn q).Contains p) : q.mem.read p = out.mem.read p := by
    rw [show q.mem = _ from link.memory, show u.mem = _ from args.memory, ← link.rsp]
    exact counter_frame _ _ _ _ (caller_outside_delta _ linkExtent p away)
  have keepMul (p : Val) (away : ¬ (fullStack s).Contains p) : out.mem.read p = s.mem.read p := by
    have mFrame := computed.frame p (fun hit => away (subset mSlice (by decide) p hit))
      (fun hit => away (subset sliceInput (by decide) p (mDest ▸ hit)))
    rw [cpu, mul.memory, mem, slotEquality] at mFrame
    exact mFrame.trans ((counter_frame _ _ _ _
      (caller_outside_delta _ linkExtent p (fun hit => away (subset sliceReturn (by decide) p hit)))).trans
      (kept_initial res data away))
  have keep (p : Val) (away : ¬(fullStack s).Contains p) : q.mem.read p = s.mem.read p :=
    (atQ p (fun hit => away (subset sliceReturn (by decide) p hit))).trans (keepMul p away)
  have wrapper : loaded instructions base u := by
    intro i hi
    have member := caller_region_contains_offset _ wrapperValid i hi
    have bytes := keepMul _ (fun h => wrapperAway _ ⟨h,member⟩)
    rw [show u.mem = _ from args.memory]
    exact (congrArg UInt8.ofBitVec bytes).trans (entry.image i hi)
  have code (i : AffineImage) : let f := Secp256k1PointAffine.X86_64.familyAt (affineBase base)
      loaded (f.bytes i) (f.address i) q := by
    dsimp only
    intro off hit
    have member := caller_region_contains_offset _ (pool.textValid i) off hit
    exact (congrArg UInt8.ofBitVec (keep _ (fun h => pool.textAway i _ ⟨h,member⟩))).trans (pool.image i off hit)
  have words {r : Region} (rValid : r.Valid) (away : (fullStack s).Disjoint r)
      (off : Nat) (fit : off + 32 ≤ r.bytes) :
      readLimbs q.mem (r.base + BitVec.ofNat 64 off) = readLimbs s.mem (r.base + BitVec.ofNat 64 off) := by
    apply limbs_agreement
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (fun h => away _ ⟨h,caller_region_contains_offset _ rValid _ (by omega)⟩)
  have modulusValues := words field.modulusValid field.modulusAway 0 (by change 32 ≤ 72; decide)
  have power := words pool.exponentValid pool.exponentAway 0 (by change 32 ≤ 32; decide)
  simp only [BitVec.add_zero] at modulusValues power
  have inputBytes (off : Nat) (fit : off + 32 ≤ 96) :
      readLimbs q.mem ((callInput q).base + BitVec.ofNat 64 off) =
        readLimbs out.mem ((callInput q).base + BitVec.ofNat 64 off) := by
    apply limbs_agreement
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact atQ _ (fun h => sep sliceReturn sliceInput (by decide) (by decide) _ ⟨h,
      caller_region_contains_offset _ (extent sliceInput (by decide)) _ (by change _ < 96; omega)⟩)
  have x := inputBytes 0 (by decide)
  simp only [BitVec.add_zero] at x
  have outReduced := computed.reduced
  rw [mDest] at outReduced
  refine ⟨args_grants a out, ⟨wrapper, entry.code, call_slot res uStack⟩, ?_⟩
  refine {
    live := link.live
    wrapper := qPC.symm ▸ code .wrapper
    power := qPC.symm ▸ code .exponentiate
    multiplier := qPC.symm ▸ code .multiply
    wrapperCode := qPC.symm ▸ pool.code .wrapper
    powerCode := qPC.symm ▸ pool.code .exponentiate
    multiplierCode := qPC.symm ▸ pool.code .multiply
    imageValid := imageEq.symm ▸ pool.imageValid
    stackRead := rd sliceStack (by decide)
    stackWrite := wr sliceStack (by decide)
    link := rd sliceReturn (by decide)
    outputRead := rd sliceOutput (by decide)
    outputWrite := wr sliceOutput (by decide)
    input := rd sliceInput (by decide)
    field := fieldEq.symm ▸ ⟨field.modulusValid, field.modulusRead⟩
    exponent := expEq.symm ▸ ⟨pool.exponentValid, pool.exponentRead⟩
    stackSize := ?_
    stackAlignment := ?_
    linkCanonical := link.returned.symm ▸ pool.continuation
    stackPoint := sep sliceStack sliceInput (by decide) (by decide)
    stackOutput := sep sliceStack sliceOutput (by decide) (by decide)
    stackCode := imageEq.symm ▸ disjoint_subsets pool.imageAway (subset sliceStack (by decide)) (fun _ h => h)
    outputPoint := fun p h => sep sliceInput sliceOutput (by decide) (by decide) p h.symm
    outputCode := imageEq.symm ▸ disjoint_subsets pool.imageAway (subset sliceOutput (by decide)) (fun _ h => h)
    linkOutput := sep sliceReturn sliceOutput (by decide) (by decide)
    fieldValue := ?_
    n0Value := ?_
    montOne := ?_
    exponentValue := ?_
    xReduced := ?_
    yReduced := ?_
    zReduced := ?_
  }
  · rw [qStack, BitVec.toNat_sub]
    change 304 ≤ (2 ^ 64 - 352 + (s.regs.get .rsp).toNat) % 2 ^ 64
    have fit := res.available
    have cap := (s.regs.get .rsp).isLt
    omega
  · rw [qStack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
    have aligned := res.aligned
    change (2 ^ 64 - 352 + (s.regs.get .rsp).toNat) % 16 = 8
    omega
  · rw [fieldEq, modulusValues]
    exact (valueAt_limbs _ _).symm.trans field.modulusValue
  · rw [fieldEq]
    have qword : q.mem.readSize .q ((modulus (mulBase base)).base + 32#64) =
        s.mem.readSize .q ((modulus (mulBase base)).base + 32#64) := by
      apply qword_agreement
      intro j hj
      exact keep _ (fun hit => field.modulusAway _ ⟨hit, by
        rw [← show BitVec.ofNat 64 32 = 32#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ field.modulusValid _ (by change _ < 72; omega)⟩)
    rw [qword, field.inverseValue]
    rfl
  · rw [fieldEq, words field.modulusValid field.modulusAway 40 (by change 72 ≤ 72; decide)]
    exact (valueAt_limbs _ _).symm.trans field.oneValue
  · rw [expEq, power]
    exact pool.exponentValue
  · rw [x, ← valueAt_limbs]; exact outReduced.x
  · rw [inputBytes 32 (by decide), ← valueAt_limbs]; exact outReduced.y
  · rw [inputBytes 64 (by decide), ← valueAt_limbs]; exact outReduced.z

end Discv5.Imported.Secp256k1PublicKey.X86_64
