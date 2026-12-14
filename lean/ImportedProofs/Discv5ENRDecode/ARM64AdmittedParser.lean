import ImportedProofs.Discv5ENRDecode.ARM64ParserContinuation

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Discv5.Zero.ARM64 (Within)

theorem ParserContinuation.permissions {base target encoded table out stack off wire r t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire r t)
    (a : BitVec 64) : t.mem.perm a = r.mem.perm a := by
  cases cont with
  | malformed _ _ _ _ _ _ memory _ => rw [memory]
  | «prefix» _ _ _ _ _ _ _ _ changed =>
    rcases changed with same | write
    · rw [same]
    · rw [write, Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm]
  | pairs _ _ _ _ _ _ _ _ _ _ _ _ startMem scan =>
    rw [(scan.exit loan).effect.perm, startMem]
    simp only [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm]

structure ParserPlacement (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Region) (off : Nat) (wire : ByteArray)
    (p : Rlp.Baseline.Placement) (auth : Authority) (s : State) : Prop where
  placement : p.valid (.decode encoded table off wire) auth
  stack : p.stack = ⟨s.sp, 0⟩
  callerLink : p.callerLink.bytes = 0
  image : (Rlp.ARM64.program p.code.base).CodeLoaded s.mem
  imageSize : p.code.bytes = Rlp.ARM64.imageBytes
  callee : target .rlpDecode = p.code.base
  returnPC : p.returnAddress = base + 0x78
  codeOut : ∀ i < (Rlp.ARM64.program p.code.base).code.length,
    ¬ out.Contains (p.code.base + BitVec.ofNat 64 i)
  codeTable : ∀ i < (Rlp.ARM64.program p.code.base).code.length,
    ¬ table.Contains (p.code.base + BitVec.ofNat 64 i)
  read : ∀ addr, auth.readable addr → ¬table.Contains addr → s.mem.canRead addr 1 = true
  write : ∀ addr, auth.writable addr → s.mem.canWrite addr 1 = true

attribute [local irreducible] Discv5.Zero.ARM64.fill

set_option maxRecDepth 12000 in
theorem runAdmittedParser {base target encoded table out off wire p auth s}
    {zeroImm rlpImm seqImm copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26}
    (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (pointers : s.readReg64 .x0 = encoded.base ∧ s.readReg64 .x1 + 480 = table.base ∧
      s.readReg64 .x2 = out.base)
    (pc : s.pc = base + 0x1c) (live : s.status = .Running) (aligned : s.sp.toNat % 16 = 0)
    (tableValid : table.Valid) (tableAlign : table.base.toNat % 8 = 0)
    (outputExtent : out.bytes = 3208)
    (capacity : table.bytes = Discv5.RLPDecode.Site.enr.itemsSize)
    (scratch : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (enough : 10240 ≤ (s.mem.read64 (s.readReg64 .x1)).toNat)
    (tableWrite : ∀ a, table.Contains a → s.mem.canWrite a 1 = true)
    (loan : PairLoan base target encoded table out s.sp)
    (frame : ParserReadFrame base target encoded table out s.sp)
    (grants : ParserGrants base target encoded table out s.sp off wire s.mem)
    (parser : ParserPlacement base target encoded table out off wire p auth s)
    (zeroImage : Discv5.Zero.ARM64.ImageLoaded (target .zero) s.mem)
    (zeroReturn : ZeroLink base target)
    (zeroApart : ∀ a, Within (target .zero) 40 a → ¬ out.Contains a)
    (zeroDisp : target .zero - (base + 0x44) = zeroImm.signExtend 64 <<< 2)
    (rlpDisp : target .rlpDecode - (base + 0x74) = rlpImm.signExtend 64 <<< 2)
    (seqDisp : target .loadBE - (base + 0x110) = seqImm.signExtend 64 <<< 2)
    (linkAlign : (base + 0x114#64).toNat % 4 = 0)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ returned t, Steps (program base target) s t ∧
      ParserContinuation base target encoded table out s.sp off wire returned t ∧
      returned.readReg64 .x19 = encoded.base ∧ returned.readReg64 .x20 = s.readReg64 .x1 ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧
      (∀ a, ¬ out.Contains a → ¬ table.Contains a → ¬ Within (s.sp + 96#64) 16 a →
        t.mem.cells a = s.mem.cells a) ∧
      (∀ i < 3208, returned.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8) ∧
      Steps (program base target) s returned ∧ Steps (program base target) returned t ∧
      (∀ a, out.Contains a → returned.mem.canRead a 1 = true) := by
  have tableFit : 8 ≤ table.bytes := by rw [capacity]; decide
  have word (i : Nat) (hi : i + 8 ≤ 24) : s.mem.canRead (encoded.base + BitVec.ofNat 64 i) 8 = true := by
    have lower := grants.input.lower
    have fit := grants.input.fits
    exact caller_region_read _ encoded grants.input.sized.1 grants.wireRead i 8 (by omega)
  have tableByte (j : Nat) (hi : j < 8) : table.Contains (table.base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ tableValid j (by omega)
  have onlyOutput {a : BitVec 64} (hit : Within (s.readReg64 .x2) 3208 a) : out.Contains a := by
    rw [pointers.2.2, ← BitVec.add_zero out.base] at hit
    exact sliceInRegion loan.outValid (off := 0) (n := 3208) loan.outFit hit
  have initWrite : s.mem.canWrite table.base 8 = true := by
    simpa only [BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] using
      caller_region_write s.mem table tableValid tableWrite 0 8 tableFit
  have outWrite : s.mem.canWrite (s.readReg64 .x2) 3208 = true := by
    rw [pointers.2.2]
    simpa only [BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] using
      caller_region_write s.mem out loan.outValid grants.outputWrite 0 3208 loan.outFit
  obtain ⟨inside, returned, path, mem, sp, x22, x19, x20, x21, result, layout, permissions, cells, reads, published⟩ :=
    runLinkedRLP grants.input tableValid tableAlign capacity admitted pointers.1 pointers.2.1 pc live
      grants.caller scratch enough (word 16 (by decide)) (word 8 (by decide)) initWrite outWrite
      zeroImage zeroReturn (by rw [pointers.2.2, ← outputExtent]; exact loan.outValid)
      aligned (fun a hit atOut => zeroApart a hit (onlyOutput atOut))
      (fun i hi hit => loan.codeOut i hi (onlyOutput hit))
      (fun a enc hit => loan.wireApart a ⟨enc, onlyOutput hit⟩)
      (fun a enc i hi eq => frame.wire a ⟨enc, eq.symm ▸ tableByte i hi⟩)
      (fun i hi j hj eq => frame.caller i hi (eq.symm ▸ tableByte j hj))
      (fun i hi hit => parser.codeOut i hi (onlyOutput hit))
      (fun i hi j hj eq => parser.codeTable i hi (eq.symm ▸ tableByte j hj))
      parser.placement parser.stack parser.callerLink parser.image parser.imageSize parser.callee
      parser.returnPC (Discv5.Bucket.ARM64.sp_aligned aligned) parser.read grants.tablePerm grants.wireRead parser.write zeroDisp rlpDisp
  have insideGrants : ParserGrants base target encoded table out s.sp off wire inside.mem := by
    rw [mem, pointers.2.2]
    exact parserGrants_afterInitialization loan frame grants tableValid tableFit
  have outputRead : ∀ a, out.Contains a → inside.mem.canRead a 1 = true := by
    rw [mem, pointers.2.2]
    exact parserOutput_readable outputExtent grants.outputPerm
  have tab : inside.readReg64 .x20 + 480 = table.base := by rw [x20, pointers.2.1]
  obtain ⟨t, after, run⟩ := continueLinkedParser result parser.returnPC tab x22 (x21.trans pointers.2.2)
    sp (sp.symm ▸ aligned) admitted capacity layout loan frame insideGrants outputRead cells reads published
    seqDisp linkAlign copyDisp loadDisp
  obtain ⟨_, _, _, scalar, _⟩ := result
  refine ⟨returned, t, appendSteps path after, run,
    (show returned.readReg64 .x19 = inside.readReg64 .x19 from congrFun scalar ⟨1, by decide⟩).trans x19,
    (show returned.readReg64 .x20 = inside.readReg64 .x20 from congrFun scalar ⟨2, by decide⟩).trans x20,
    fun a => (run.permissions loan a).trans (permissions a), ?_, ?_, path, after,
    fun a h => reads a 1 (outputRead a h)⟩
  · intro a outApart tableApart stackApart
    have after := run.frame loan outApart stackApart
    have first := cells a tableApart
    rw [mem] at first
    have descriptorApart (i : Nat) (hi : i < 8) :
        a ≠ table.base + BitVec.ofNat 64 i :=
      fun same => tableApart (same.symm ▸ tableByte i hi)
    have noOutput : ¬ Within (s.readReg64 .x2) 3208 a := fun h => outApart (onlyOutput h)
    exact after.trans (first.trans ((writeWord_outside _ _ _ descriptorApart).trans
      (Discv5.Zero.ARM64.fill_outside _ _ _ noOutput)))
  · intro i hi
    let a := out.base + BitVec.ofNat 64 i
    have outAt : out.Contains a := caller_region_contains_offset _ loan.outValid _ (by have := loan.outFit; omega)
    have tableApart : ¬ table.Contains a := fun h => loan.tableApart _ ⟨h, outAt⟩
    have same := cells a tableApart
    rw [mem] at same
    have desc (k : Nat) (small : k < 8) : a ≠ table.base + BitVec.ofNat 64 k :=
      fun h => tableApart (h.symm ▸ tableByte k small)
    change returned.mem.read8 a = 0#8
    rw [Memory.read8, same, writeWord_outside _ _ _ desc]
    change (Discv5.Zero.ARM64.fill s.mem (s.readReg64 .x2) 3208).read8 a = 0#8
    rw [pointers.2.2]
    exact Discv5.Zero.ARM64.fill_zero _ _ _ ⟨i, hi, rfl⟩


end Discv5.ENRDecode.ARM64
