import ImportedProofs.Secp256k1PublicKey.RISCV64.RawPreparation
import ImportedProofs.Secp256k1PublicKey.RISCV64.ActuallyLinked

set_option maxRecDepth 12000

set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint disjoint_subsets)
open Crypto.Keccak256 (byteLength)
open Secp256k1PointDouble (prime)
open Secp256k1PointMul.RISCV64 (Image source scalar destination stack modulus b3 imageRegion fetchRegion
  ValueAt scalarAt pointAt Reduced)

structure MultiplyPool (base : Addr) (s : CPU) : Prop where
  code : Loaded (mulFamily base) s.mem
  codeValid : ∀ i, (fetchRegion (mulBase base) i).Valid
  codeAligned : ∀ i, (fetchRegion (mulBase base) i).base.toNat % 2 = 0
  codeExec : ∀ i, s.mem.canExec (fetchRegion (mulBase base) i).base (fetchRegion (mulBase base) i).bytes = true
  codeAway : ∀ i, (fullStack s).Disjoint (fetchRegion (mulBase base) i)
  continuationOutside : ∀ i, ¬ (imageRegion (mulBase base) i).Contains (base + 0x218#64)
  modulusRead : Readable s.mem (modulus (mulBase base))
  b3Read : Readable s.mem (b3 (mulBase base))
  modulusAway : (fullStack s).Disjoint (modulus (mulBase base))
  b3Away : (fullStack s).Disjoint (b3 (mulBase base))
  modulusValue : ValueAt s.mem (modulus (mulBase base)).base = prime
  inverseValue : (s.mem.read64 ((modulus (mulBase base)).base + 32#64)).toNat = 0xd838091dd2253531
  oneValue : ValueAt s.mem ((modulus (mulBase base)).base + 40#64) = 0x1000003d1
  b3Value : ValueAt s.mem (b3 (mulBase base)).base = 0x1500005025

def mulEntry (s : CPU) := mulJump.step (multiplySite s)

structure MultiplyResources (base : Addr) (s : CPU) : Prop where
  certified : WrapperCertified base s throughMultiply
  progress : MemoryProgress s (mulEntry s)
  stack : (mulEntry s).reg 2 = s.reg 2 - 400#64
  savedMem : ∀ p, (savedRegion s).Contains p →
    (mulEntry s).mem.cells p = (Secp256k1PointDouble.RISCV64.savedMemory s).cells p
  continuation : (mulEntry s).reg 1 = base + 0x218#64
  output : (mulEntry s).reg 10 = (mulEntry s).reg 2 + 128#64
  scalarAddress : (mulEntry s).reg 11 = (mulEntry s).reg 2
  sourceAddress : (mulEntry s).reg 12 = (mulEntry s).reg 11 + 32#64
  scalar : scalarAt (mulEntry s) = (digestWords s.mem (s.reg 10)).value
  generatorValue : pointAt (mulEntry s).mem (source (mulEntry s)).base = generator
  raw : RawMultiply (mulBase base) (mulEntry s)

private theorem odd_offset {a b : Addr} (eq : a = b + 0x218#64) (even : b.toNat % 2 = 0) :
    a.toNat % 2 = 0 := by
  rw [eq, BitVec.toNat_add]
  change ((b.toNat + 536) % 2 ^ 64) % 2 = 0
  omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5500000 in
theorem admit_multiply {base : Addr} {s : CPU} (entry : EntryGrants base s)
    (generatorPool : GeneratorPool base s) (pool : MultiplyPool base s)
    (valid : validScalar (digestWords s.mem (s.reg 10)).value) : MultiplyResources base s := by
  let front := entry.rejection
  let u := dispatched s
  have ds := front.entry.dispatch
  have pc := valid_dispatch_pc entry valid
  have stackU : u.reg 2 = s.reg 2 - 400#64 := ds.stack
  have before := dispatch_progress entry
  have admitted := generatorPool.preparation entry.stack stackU pc before
  have prepared : PreparedValues u (prepareSite s) := admitted.values
  have after : MemoryProgress s (prepareSite s) := prepared_progress entry.stack stackU before prepared
  have native := multiply_prefix_certified entry.text (front.front.dispatch entry.text entry.pc) pc
    (generatorPool.authorizes entry.stack stackU pc before)
  let site := multiplySite s
  let child := mulEntry s
  have args := multiply_args_effect (prepareSite s)
  have atCall : site.pc = base + BitVec.ofNat 64 mulCall := by
    change (Crypto.X25519.Invert.RISCV64.execute mulArguments (prepareSite s)).pc = _
    rw [args.1, show (prepareSite s).pc = _ from prepared.machine.pc, pc]
    simp [mulCall, BitVec.add_assoc]
  have call := mul_branch base site atCall
  have st : child.reg 2 = s.reg 2 - 400#64 := call.stack.trans (args.2.1.trans (prepared.machine.stack.trans stackU))
  have out : child.reg 10 = child.reg 2 + 128#64 := call.result.trans
    (args.2.2.1.trans (congrArg (· + 128#64) (args.2.1.symm.trans call.stack.symm)))
  have key : child.reg 11 = u.reg 2 := call.input.trans (args.2.2.2.1.trans prepared.machine.stack)
  have input : child.reg 12 = u.reg 2 + 32#64 := (mul_source site).trans (args.2.2.2.2.1.trans
    (congrArg (· + 32#64) prepared.machine.stack))
  have mem : child.mem = (prepareSite s).mem := call.memory.trans args.2.2.2.2.2
  have progress : MemoryProgress s child := by
    refine ⟨fun p h => ?_, fun a h => ?_, fun p => ?_⟩
    · exact (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) mem).trans (after.frame p h)
    · exact (congrArg a.permitted mem).trans (after.grants a h)
    · exact (congrArg (fun m : Crypto.RISCV64.Memory => m.perm p) mem).trans (after.perms p)
  have sliceStack : stack child = regionSlice (fullStack s) 0 992 := by
    unfold stack Secp256k1PointMul.RISCV64.privateBytes regionSlice fullStack
    rw [st]
    apply congrArg (fun a => Region.mk a 992)
    bv_omega
  have sliceKey : scalar child = regionSlice (fullStack s) 992 32 := by
    unfold scalar regionSlice fullStack
    rw [key, stackU]
    apply congrArg (fun a => Region.mk a 32)
    bv_omega
  have sliceIn : source child = regionSlice (fullStack s) 1024 96 := by
    unfold source regionSlice fullStack
    rw [input, stackU]
    apply congrArg (fun a => Region.mk a 96)
    bv_omega
  have sliceOut : destination child = regionSlice (fullStack s) 1120 96 := by
    unfold destination regionSlice fullStack
    rw [out, st]
    apply congrArg (fun a => Region.mk a 96)
    bv_omega
  have incl {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1392) := contains_sub entry.stack slice fit
  have read {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1392) (aligned : off % 8 = 0) : Readable child.mem r :=
    slice.symm ▸ progress.readable (entry.stack.subRead fit aligned)
  have write {r : Region} {off n : Nat} (slice : r = regionSlice (fullStack s) off n)
      (fit : off + n ≤ 1392) (aligned : off % 8 = 0) : Writable child.mem r :=
    slice.symm ▸ progress.writable (entry.stack.subWrite fit aligned)
  have sep {r q : Region} {off n i m : Nat} (a : r = regionSlice (fullStack s) off n)
      (b : q = regionSlice (fullStack s) i m) (disjoint : off + n ≤ i) (fit : i + m ≤ 1392) :
      r.Disjoint q := a.symm ▸ b.symm ▸ regionSlices_disjoint _ _ _ _ _ entry.stack.valid disjoint fit
  have gX : ValueAt child.mem (source child).base = generatorXM := by
    change (Crypto.P256.ModAdd.RISCV64.readLimbs child.mem (child.reg 12)).value = _
    rw [mem, input]
    exact prepared.x
  have gY : ValueAt child.mem ((source child).base + 32#64) = generatorYM := by
    change (Crypto.P256.ModAdd.RISCV64.readLimbs child.mem (child.reg 12 + 32#64)).value = _
    rw [mem, input, BitVec.add_assoc]
    exact prepared.y
  have gZ : ValueAt child.mem ((source child).base + 64#64) = generatorZM := by
    change (Crypto.P256.ModAdd.RISCV64.readLimbs child.mem (child.reg 12 + 64#64)).value = _
    rw [mem, input, BitVec.add_assoc]
    exact prepared.z
  have gen : pointAt child.mem (source child).base = generator := by
    change Secp256k1PointDouble.montgomeryPoint (ValueAt child.mem (source child).base)
      (ValueAt child.mem ((source child).base + 32#64)) (ValueAt child.mem ((source child).base + 64#64)) = _
    rw [gX,gY,gZ]
    exact generator_decode
  have d : scalarAt child = (digestWords s.mem (s.reg 10)).value := by
    change (Crypto.P256.ModAdd.RISCV64.readLimbs child.mem (child.reg 11)).value = _
    rw [mem,key]
    exact prepared.scalar.trans (congrArg Crypto.P256.ModAdd.Words.value ds.scalar)
  have const {r : Region} (extent : r.Valid) (away : (fullStack s).Disjoint r) (i : Nat)
      (fit : i + 32 ≤ r.bytes) :
      ValueAt child.mem (r.base + BitVec.ofNat 64 i) = ValueAt s.mem (r.base + BitVec.ofNat 64 i) :=
    congrArg Crypto.P256.ModAdd.Words.value (progress.limbs extent away i fit)
  have keyReg : child.reg 11 = child.reg 2 := key.trans (stackU.trans st.symm)
  have sourceReg : child.reg 12 = child.reg 11 + 32#64 := input.trans (congrArg (· + 32#64) key.symm)
  refine ⟨native,progress,st,?_,call.link,out,keyReg,sourceReg,d,gen,?_⟩
  · intro p hit
    have unchanged : ¬ (preparedArea u).Contains p := fun inside =>
      sep (preparation_slice stackU) (saved_slice s) (by decide) (by decide) p ⟨inside,hit⟩
    change child.mem.cells p = _
    have dispatchMem : u.mem = Secp256k1PointDouble.RISCV64.savedMemory s := ds.memory
    calc
      child.mem.cells p = (prepareSite s).mem.cells p :=
        congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) mem
      _ = u.mem.cells p := prepared.frame p unchanged
      _ = (Secp256k1PointDouble.RISCV64.savedMemory s).cells p :=
        congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) dispatchMem
  · refine {
      pc := call.pc
      loaded := progress.code (mulFamily base) pool.code ?_ ?_
      codeValid := pool.codeValid
      codeAligned := pool.codeAligned
      codeExec := fun i => progress.exec (pool.codeExec i)
      stackSize := ?_
      stackAligned := ?_
      returnAligned := odd_offset call.link entry.text.aligned
      returnOutside := fun i => call.link.symm ▸ pool.continuationOutside i
      inputRead := read sliceIn (by decide) (by decide)
      scalarRead := read sliceKey (by decide) (by decide)
      stackRead := read sliceStack (by decide) (by decide)
      stackWrite := write sliceStack (by decide) (by decide)
      outputWrite := write sliceOut (by decide) (by decide)
      modulusRead := progress.readable pool.modulusRead
      b3Read := progress.readable pool.b3Read
      stackInput := sep sliceStack sliceIn (by decide) (by decide)
      stackScalar := sep sliceStack sliceKey (by decide) (by decide)
      stackOutput := sep sliceStack sliceOut (by decide) (by decide)
      stackCode := fun i => disjoint_subsets (pool.codeAway i) (incl sliceStack (by decide)) (fun _ h => h)
      stackModulus := disjoint_subsets pool.modulusAway (incl sliceStack (by decide)) (fun _ h => h)
      stackB3 := disjoint_subsets pool.b3Away (incl sliceStack (by decide)) (fun _ h => h)
      outputCode := fun i => disjoint_subsets (pool.codeAway i) (incl sliceOut (by decide)) (fun _ h => h)
      outputModulus := disjoint_subsets pool.modulusAway (incl sliceOut (by decide)) (fun _ h => h)
      outputB3 := disjoint_subsets pool.b3Away (incl sliceOut (by decide)) (fun _ h => h)
      outputInput := fun p h => sep sliceIn sliceOut (by decide) (by decide) p h.symm
      outputScalar := fun p h => sep sliceKey sliceOut (by decide) (by decide) p h.symm
      modulusValue := by
        have same := const pool.modulusRead.extent pool.modulusAway 0 (by change 32 ≤ 72; decide)
        simpa only [BitVec.add_zero,pool.modulusValue] using same
      inverseValue := (congrArg BitVec.toNat (progress.word pool.modulusRead.extent pool.modulusAway 32
        (by change 40 ≤ 72; decide))).trans pool.inverseValue
      oneValue := (const pool.modulusRead.extent pool.modulusAway 40 (by change 72 ≤ 72; decide)).trans pool.oneValue
      b3Value := by
        have same := const pool.b3Read.extent pool.b3Away 0 (by change 32 ≤ 32; decide)
        simpa only [BitVec.add_zero,pool.b3Value] using same
      reduced := ⟨gX.symm ▸ generator_reduced.1, gY.symm ▸ generator_reduced.2.1, gZ.symm ▸ generator_reduced.2.2⟩
      point := by rw [gen]; exact generator_valid }
    · intro i
      have ext := pool.codeValid i
      change (fetchRegion (mulBase base) i).base.toNat + byteLength ((mulFamily base).bytes i) ≤ 2 ^ 64
      change (fetchRegion (mulBase base) i).base.toNat + (byteLength ((mulFamily base).bytes i) + 2) ≤ 2 ^ 64 at ext
      omega
    · intro i p h
      exact pool.codeAway i p ⟨h.1,h.2.1,by
        have lim := h.2.2
        change p.toNat < (fetchRegion (mulBase base) i).base.toNat + byteLength ((mulFamily base).bytes i) at lim
        change p.toNat < (fetchRegion (mulBase base) i).base.toNat + (byteLength ((mulFamily base).bytes i) + 2)
        omega⟩
    · rw [st, BitVec.toNat_sub_of_le (by change 400 ≤ (s.reg 2).toNat; have := entry.stack.size; omega)]
      change 992 ≤ (s.reg 2).toNat - 400
      have := entry.stack.size
      omega
    · rw [st, BitVec.toNat_sub]
      change ((2 ^ 64 - 400 + (s.reg 2).toNat) % 2 ^ 64) % 16 = 0
      have := entry.stack.aligned
      omega

end Discv5.Imported.Secp256k1PublicKey.RISCV64
