import ImportedProofs.Secp256k1PointAffine.ARM64.Flow
import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenEntry

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.P256.ModPow.ARM64
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_code viewMemory_readable viewMemory_writable viewMemory_scoped
  image_materialized readable_materialized ChildBorrow)

structure PowerArguments (base : Word) (s : State) : Prop where
  pc : s.pc = powBase base
  alive : s.status = .Running
  code : (images base .exponentiate).CodeLoaded s.mem
  child : (images base .multiply).CodeLoaded s.mem
  validCode : (wrapperCode (powBase base)).Valid
  validChild : (multiplierCode (powBase base)).Valid
  stackSize : 160 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  baseAlignment : (leftInput s).base.toNat % 8 = 0
  exponentAlignment : (publicInput s).base.toNat % 8 = 0
  tableAlignment : (constants s).base.toNat % 8 = 0
  outputAlignment : (destination s).base.toNat % 8 = 0
  stackBase : (stack s).Disjoint (leftInput s)
  stackExponent : (stack s).Disjoint (publicInput s)
  stackTable : (stack s).Disjoint (constants s)
  stackOutput : (stack s).Disjoint (destination s)
  stackCode : (stack s).Disjoint (wrapperCode (powBase base))
  stackChild : (stack s).Disjoint (multiplierCode (powBase base))
  outputCode : (destination s).Disjoint (wrapperCode (powBase base))
  outputChild : (destination s).Disjoint (multiplierCode (powBase base))
  stackAccess : Writable s.mem (stack s)
  baseAccess : Readable s.mem (leftInput s)
  expAccess : Readable s.mem (publicInput s)
  tableAccess : Readable s.mem (constants s)
  outputAccess : Writable s.mem (destination s)
  modulo : Crypto.P256.ModMul.Modulus (modulusValue s) (inverseWord s)
  baseReduced : originalBase s < modulusValue s
  tableOne : (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.readReg64 .x3 + 40#64)).value =
    Crypto.P256.ModPow.encodeMont (modulusValue s) 1

private theorem protected_input (base : Word) (s : State) (p : Word)
    (hit : (leftInput s).Contains p ∨ (publicInput s).Contains p ∨ (constants s).Contains p) :
    (scopeAt (powBase base) s).protected p := by
  by_cases output : (destination s).Contains p
  · exact .inr (.inr output)
  · exact .inl (.inr (.inr ⟨hit, output⟩))

set_option maxRecDepth 8192 in
private theorem power_code_bytes (base : Word) :
    (images base .exponentiate).code.length = 216 := by
  change (images 0#64 .exponentiate).code.length = 216
  decide +kernel

set_option maxRecDepth 8192 in
private theorem multiply_code_bytes (base : Word) :
    (images base .multiply).code.length = 872 := by
  change (images 0#64 .multiply).code.length = 872
  decide +kernel

noncomputable def PowerArguments.invocation {base : Word} {s : State}
    (h : PowerArguments base s) : PowerInvocation base := by
  let scope := scopeAt (powBase base) s
  have stackMem := viewMemory_writable (scope := scope) h.stackAccess (fun _ hit => .inl hit)
  have outputMem := viewMemory_writable (scope := scope) h.outputAccess (fun _ hit => .inr hit)
  have leftMem := viewMemory_readable (scope := scope) h.baseAccess
    (fun p hit => protected_input base s p (.inl hit))
  have exponentMem := viewMemory_readable (scope := scope) h.expAccess
    (fun p hit => protected_input base s p (.inr (.inl hit)))
  have tableMem := viewMemory_readable (scope := scope) h.tableAccess
    (fun p hit => protected_input base s p (.inr (.inr hit)))
  refine {
    cpu := powerView base s
    pc := h.pc
    alive := h.alive
    code := ?_
    child := ?_
    validCode := h.validCode
    validChild := h.validChild
    stackSize := h.stackSize
    stackAlignment := h.stackAlignment
    returnAlignment := h.returnAlignment
    baseAlignment := h.baseAlignment
    exponentAlignment := h.exponentAlignment
    tableAlignment := h.tableAlignment
    outputAlignment := h.outputAlignment
    baseValid := leftMem.valid
    exponentValid := exponentMem.valid
    tableValid := tableMem.valid
    outputValid := outputMem.valid
    stackBase := h.stackBase
    stackExponent := h.stackExponent
    stackTable := h.stackTable
    stackOutput := h.stackOutput
    stackCode := h.stackCode
    stackChild := h.stackChild
    outputCode := h.outputCode
    outputChild := h.outputChild
    stackRead := stackMem.toReadable.bytes
    stackWrite := stackMem.writes
    baseRead := leftMem.bytes
    expRead := exponentMem.bytes
    tableRead := tableMem.bytes
    outputWrite := outputMem.writes
    modulo := h.modulo
    baseReduced := h.baseReduced
    tableOne := h.tableOne
    permissions := viewMemory_scoped scope s.mem }
  · apply viewMemory_code h.code
    intro p hit
    rw [power_code_bytes] at hit
    exact .inl (.inl hit)
  · apply viewMemory_code h.child
    intro p hit
    rw [multiply_code_bytes] at hit
    exact .inl (.inr (.inl hit))

theorem PowerArguments.invocation_cpu {base : Word} {s : State} (h : PowerArguments base s) :
    h.invocation.cpu = powerView base s := rfl

theorem PowerArguments.materialized {base : Word} {s : State} (h : PowerArguments base s)
    (p : Word) (hit : (scopeAt (powBase base) s).protected p) : s.mem.isLazyFree p = false := by
  rcases hit with shared | exclusive
  · rcases shared with wrapperHit | childHit | inputHit
    · apply image_materialized h.code
      rw [power_code_bytes]
      exact wrapperHit
    · apply image_materialized h.child
      rw [multiply_code_bytes]
      exact childHit
    · rcases inputHit.1 with z | exponent | modulus
      · exact readable_materialized h.baseAccess p z
      · exact readable_materialized h.expAccess p exponent
      · exact readable_materialized h.tableAccess p modulus
  · rcases exclusive with onStack | output
    · exact readable_materialized h.stackAccess.toReadable p onStack
    · exact readable_materialized h.outputAccess.toReadable p output

noncomputable def Prefix.ofPowerArguments {s : State} {parent : BorrowScope}
    (entryGrants : EntryGrants s) (live : s.status = .Running)
    (loaded : (affineImage s.pc).CodeLoaded s.mem)
    (multiplier : (images s.pc .multiply).CodeLoaded s.mem)
    (power : PowerArguments s.pc (powerEntry s))
    (loans : ChildBorrow parent (scopeAt (powBase s.pc) (powerEntry s))) :
    Prefix s parent where
  grants := entryGrants
  live := live
  loaded := loaded
  multiplier := multiplier
  power := power.invocation
  admitted := power.invocation_cpu
  loans := loans
  stable := power.materialized

end Discv5.Imported.Secp256k1PointAffine.ARM64
