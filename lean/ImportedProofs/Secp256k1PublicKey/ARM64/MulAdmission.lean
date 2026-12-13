import ImportedProofs.Secp256k1PointMul.ARM64.ImageGeometry
import ImportedProofs.Secp256k1PointMul.ARM64.Shared

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Secp256k1PointDouble (Valid prime)
open Secp256k1PointMul.ARM64

/-- Arithmetic child resources on the actual state at the target of the wrapper's BL. -/
structure MulResources (base : Word) (cpu : Arm64.State) : Prop where
  pc : cpu.pc = base
  live : cpu.status = .Running
  loaded : ImagesLoaded base cpu.mem
  codeValid : ∀ image, (codeRegion base image).Valid
  stackAvailable : privateBytes ≤ cpu.sp.toNat
  stackAligned : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ image, ¬ (codeRegion base image).Contains (cpu.readReg64 .lr)
  sourceValid : (source cpu).Valid
  scalarValid : (scalar cpu).Valid
  outputValid : (destination cpu).Valid
  sourceAligned : (source cpu).base.toNat % 8 = 0
  scalarAligned : (scalar cpu).base.toNat % 8 = 0
  outputAligned : (destination cpu).base.toNat % 8 = 0
  modulusValid : (modulus base).Valid
  b3Valid : (b3 base).Valid
  modulusAligned : (modulus base).base.toNat % 8 = 0
  b3Aligned : (b3 base).base.toNat % 8 = 0
  stackSource : (stack cpu).Disjoint (source cpu)
  stackScalar : (stack cpu).Disjoint (scalar cpu)
  stackOutput : (stack cpu).Disjoint (destination cpu)
  stackCode : ∀ image, (stack cpu).Disjoint (codeRegion base image)
  stackModulus : (stack cpu).Disjoint (modulus base)
  stackB3 : (stack cpu).Disjoint (b3 base)
  outputCode : ∀ image, (destination cpu).Disjoint (codeRegion base image)
  outputModulus : (destination cpu).Disjoint (modulus base)
  outputB3 : (destination cpu).Disjoint (b3 base)
  sourceRead : Readable (source cpu) cpu.mem
  scalarRead : Readable (scalar cpu) cpu.mem
  stackRead : Readable (stack cpu) cpu.mem
  stackWrite : Writable (stack cpu) cpu.mem
  outputWrite : Writable (destination cpu) cpu.mem
  modulusRead : Readable (modulus base) cpu.mem
  b3Read : Readable (b3 base) cpu.mem
  modulusValue : ValueAt cpu.mem (modulus base).base = prime
  inverseValue : cpu.mem.read64 ((modulus base).base + 32) = 0xd838091dd2253531
  oneValue : ValueAt cpu.mem ((modulus base).base + 40) = 0x1000003d1
  b3Value : ValueAt cpu.mem (b3 base).base = 0x1500005025
  reduced : Reduced cpu.mem (source cpu).base
  point : Valid (pointAt cpu.mem (source cpu).base)

set_option maxRecDepth 19000 in
set_option maxHeartbeats 8000000 in
noncomputable def MulResources.invocation {base : Word} {s : Arm64.State}
    (h : MulResources base s) : Invocation base := by
  let sc := scopeAt base s
  have sameScope : scopeAt base (view sc s) = sc := by
    simp only [scopeAt, stack, scalar, source, destination, view_sp, view_reg, sc]
  refine {
    cpu := view sc s
    pc := h.pc
    live := h.live
    loaded := ?_
    codeValid := h.codeValid
    stackAvailable := h.stackAvailable
    stackAligned := h.stackAligned
    returnAligned := by simpa only [view_reg] using h.returnAligned
    returnOutside := by simpa only [view_reg] using h.returnOutside
    sourceValid := by simpa only [source, view_reg] using h.sourceValid
    scalarValid := by simpa only [scalar, view_reg] using h.scalarValid
    outputValid := by simpa only [destination, view_reg] using h.outputValid
    sourceAligned := by simpa only [source, view_reg] using h.sourceAligned
    scalarAligned := by simpa only [scalar, view_reg] using h.scalarAligned
    outputAligned := by simpa only [destination, view_reg] using h.outputAligned
    modulusValid := h.modulusValid
    b3Valid := h.b3Valid
    modulusAligned := h.modulusAligned
    b3Aligned := h.b3Aligned
    stackSource := by simpa only [stack, source, view_sp, view_reg] using h.stackSource
    stackScalar := by simpa only [stack, scalar, view_sp, view_reg] using h.stackScalar
    stackOutput := by simpa only [stack, destination, view_sp, view_reg] using h.stackOutput
    stackCode := h.stackCode
    stackModulus := h.stackModulus
    stackB3 := h.stackB3
    outputCode := by simpa only [destination, view_reg] using h.outputCode
    outputModulus := by simpa only [destination, view_reg] using h.outputModulus
    outputB3 := by simpa only [destination, view_reg] using h.outputB3
    sourceRead := ?_
    scalarRead := ?_
    stackRead := ?_
    stackWrite := ?_
    outputWrite := ?_
    modulusRead := ?_
    b3Read := ?_
    modulusValue := (value_view _ _ _).trans h.modulusValue
    inverseValue := (restricted_read64 _ _ _).trans h.inverseValue
    oneValue := (value_view _ _ _).trans h.oneValue
    b3Value := (value_view _ _ _).trans h.b3Value
    reduced := ?_
    point := ?_
    permissions := sameScope.symm ▸ view_scoped sc s.mem
  }
  · intro i
    apply code_view (h.loaded i)
    rw [image_base, image_bytes]
    exact fun off fit => Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (h.codeValid i) off fit⟩)
  · simp only [source, view_reg, view_mem]
    intro p hit
    by_cases out : (destination s).Contains p
    · exact restrict_byte_read (Or.inr (Or.inr out)) (h.sourceRead p hit)
    · exact restrict_byte_read (Or.inl (Or.inr (Or.inr (Or.inr ⟨Or.inr hit, out⟩)))) (h.sourceRead p hit)
  · simp only [scalar, view_reg, view_mem]
    intro p hit
    by_cases out : (destination s).Contains p
    · exact restrict_byte_read (Or.inr (Or.inr out)) (h.scalarRead p hit)
    · exact restrict_byte_read (Or.inl (Or.inr (Or.inr (Or.inr ⟨Or.inl hit, out⟩)))) (h.scalarRead p hit)
  · exact fun p hit => restrict_byte_read (Or.inr (Or.inl hit)) (h.stackRead p hit)
  · exact fun p hit => restrict_byte_write (Or.inl hit) (h.stackWrite p hit)
  · simp only [destination, view_reg, view_mem]
    exact fun p hit => restrict_byte_write (Or.inr hit) (h.outputWrite p hit)
  · exact fun p hit => restrict_byte_read (Or.inl (Or.inr (Or.inl hit))) (h.modulusRead p hit)
  · exact fun p hit => restrict_byte_read (Or.inl (Or.inr (Or.inr (Or.inl hit)))) (h.b3Read p hit)
  · constructor
    · simpa only [source, view_reg, value_view] using h.reduced.x
    · simpa only [source, view_reg, value_view] using h.reduced.y
    · simpa only [source, view_reg, value_view] using h.reduced.z
  · simpa only [source, view_reg, point_view] using h.point

end Discv5.Imported.Secp256k1PublicKey.ARM64
