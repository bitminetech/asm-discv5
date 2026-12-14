import ImportedProofs.Discv5ENRDecode.ARM64DecompressMapping

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1Verify
open Discv5.Imported.Secp256k1Verify.ARM64 (Entry CurveConstants images linked LiftImage orderRecordOffset inverseExponentOffset halfOrderOffset)
open Discv5.Imported.Secp256k1Verify.ARM64
  renaming stack → verifyStack, output → verifyOutput, input → verifyInput,
    hash → verifyHash, signature → verifySignatureRegion

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure VerifyOrderLiterals (base : BitVec 64) (m : Memory) : Prop where
  value : (readLimbs m (base + BitVec.ofNat 64 orderRecordOffset)).value = order
  word : m.read64 (base + BitVec.ofNat 64 (orderRecordOffset + 32)) = BitVec.ofNat 64 montgomeryWord
  one : (readLimbs m (base + BitVec.ofNat 64 (orderRecordOffset + 40))).value = encodeMont order 1
  r2 : (readLimbs m (base + BitVec.ofNat 64 (orderRecordOffset + 72))).value = montgomeryR2
  exp : (readLimbs m (base + BitVec.ofNat 64 inverseExponentOffset)).value = order - 2
  lowS : (readLimbs m (base + BitVec.ofNat 64 halfOrderOffset)).value = halfOrder

private theorem limbs_staged (paint : BitVec 64 → Bool) (m : Memory) (address : BitVec 64) :
    readLimbs (eagerOn paint m) address = readLimbs m address := by
  simp [readLimbs, Memory.read64]

private theorem orderLiterals_staged {base : BitVec 64} {m : Memory} {paint : BitVec 64 → Bool}
    (h : VerifyOrderLiterals base m) : VerifyOrderLiterals base (eagerOn paint m) :=
  ⟨by rw [limbs_staged]; exact h.value,
    by simpa only [Memory.read64, eagerOn_read8] using h.word,
    by rw [limbs_staged]; exact h.one, by rw [limbs_staged]; exact h.r2,
    by rw [limbs_staged]; exact h.exp, by rw [limbs_staged]; exact h.lowS⟩

private theorem curveConstants_staged {s : State} {paint : BitVec 64 → Bool}
    (h : CurveConstants s) : CurveConstants (s.setMem (eagerOn paint s.mem)) := by
  have pc : (s.setMem (eagerOn paint s.mem)).pc = s.pc := rfl
  have mem : (s.setMem (eagerOn paint s.mem)).mem = eagerOn paint s.mem := rfl
  exact ⟨by rw [mem, pc, limbs_staged]; exact h.gx, by rw [mem, pc, limbs_staged]; exact h.gy,
    by rw [mem, pc, limbs_staged]; exact h.b3, by rw [mem, pc, limbs_staged]; exact h.exp⟩

structure VerifyMappedCall (s : State) : Prop where
  live : s.status = .Running
  code : ∀ routine, (images s.pc routine).CodeLoaded s.mem
  within : ∀ routine i, i < (images s.pc routine).code.length →
    (linked s).Contains ((images s.pc routine).base + BitVec.ofNat 64 i)
  stackSize : 1856 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  codeAlignment : s.pc.toNat % 8 = 0
  stackGrant : MutableMapping s.mem (verifyStack s)
  inputGrant : Readable s.mem (verifyInput s)
  hashGrant : Readable s.mem (verifyHash s)
  signatureGrant : Readable s.mem (verifySignatureRegion s)
  continuationAligned : (s.readReg64 .lr).toNat % 4 = 0
  continuationOutside : ¬(linked s).Contains (s.readReg64 .lr)
  outputGrant : MutableMapping s.mem (verifyOutput s)
  imageGrant : Readable s.mem (linked s)
  stackInput : (verifyStack s).Disjoint (verifyInput s)
  stackHash : (verifyStack s).Disjoint (verifyHash s)
  stackSignature : (verifyStack s).Disjoint (verifySignatureRegion s)
  stackOutput : (verifyStack s).Disjoint (verifyOutput s)
  stackCode : (verifyStack s).Disjoint (linked s)
  outputInput : (verifyOutput s).Disjoint (verifyInput s)
  outputHash : (verifyOutput s).Disjoint (verifyHash s)
  outputSignature : (verifyOutput s).Disjoint (verifySignatureRegion s)
  outputCode : (verifyOutput s).Disjoint (linked s)
  fieldLiterals : DecompressLiterals (LiftImage s).base s.mem
  orderLiterals : VerifyOrderLiterals s.pc s.mem
  curveLiterals : CurveConstants s

theorem VerifyMappedCall.supplierEntry {s : State} (mapped : VerifyMappedCall s) :
    let paint := markMutable (verifyStack s) (verifyOutput s)
    Entry (s.setMem (eagerOn paint s.mem)) ∧ CurveConstants (s.setMem (eagerOn paint s.mem)) := by
  intro paint
  have clear {r : Crypto.Baseline.Region} (stack : (verifyStack s).Disjoint r)
      (point : (verifyOutput s).Disjoint r) {a : BitVec 64} (h : r.Contains a) : paint a = false :=
    markMutable_clear (fun x => stack a ⟨x, h⟩) (fun x => point a ⟨x, h⟩)
  have field := mapped.fieldLiterals.staged (paint := paint)
  have order := orderLiterals_staged (paint := paint) mapped.orderLiterals
  exact ⟨⟨mapped.live, fun r => codeLoaded_staged (mapped.code r) (fun i hi =>
      clear mapped.stackCode mapped.outputCode (mapped.within r i hi)),
    mapped.stackSize, mapped.stackAligned, mapped.codeAlignment,
    mapped.stackGrant.staged (fun _ h => markMutable_true.mpr (.inl h)),
    Readable.staged mapped.inputGrant (fun _ h => clear mapped.stackInput mapped.outputInput h),
    Readable.staged mapped.hashGrant (fun _ h => clear mapped.stackHash mapped.outputHash h),
    Readable.staged mapped.signatureGrant (fun _ h => clear mapped.stackSignature mapped.outputSignature h),
    mapped.continuationAligned, mapped.continuationOutside,
    mapped.outputGrant.staged (fun _ h => markMutable_true.mpr (.inr h)),
    Readable.staged mapped.imageGrant (fun _ h => clear mapped.stackCode mapped.outputCode h),
    mapped.stackInput, mapped.stackHash, mapped.stackSignature, mapped.stackOutput, mapped.stackCode,
    mapped.outputInput, mapped.outputHash, mapped.outputSignature, mapped.outputCode,
    field.modulus, field.inverse, field.one, field.r2, field.seven, field.exponent,
    order.value, order.word, order.one, order.r2, order.exp, order.lowS⟩,
    curveConstants_staged mapped.curveLiterals⟩

theorem VerifyMappedCall.callGrants {base target initial s}
    (mapped : VerifyMappedCall (verifyEntry base target s))
    (loaded : (program base target).CodeLoaded s.mem)
    (continuation : ∀ r, (images (target .verify) r).fetch (base + 0x47c) = none)
    (validPermission : s.mem.allPerm (fun p => p.r) (s.readReg64 .x20 + 472#64) 8 = true)
    (saved : SavedReturnFrame initial s)
    (stackApart : ∀ i < 96, ¬ (verifyStack (verifyEntry base target s)).Contains (s.sp + BitVec.ofNat 64 i))
    (outputApart : ∀ i < 96, ¬ (verifyOutput (verifyEntry base target s)).Contains (s.sp + BitVec.ofNat 64 i)) :
    VerifyCallGrants base target initial s :=
  ⟨loaded, continuation, validPermission,
    ⟨_, fun _ => False, fun _ h => h.elim, fun _ => markMutable_clear, mapped.supplierEntry⟩,
    saved, stackApart, outputApart⟩

end Discv5.ENRDecode.ARM64
