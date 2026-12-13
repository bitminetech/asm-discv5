import ImportedProofs.Secp256k1PointAffine.X86_64.PowerGeometry

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.P256.ModMul.X86_64 (readLimbs)

open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (stack returnSlot destination input exponentInput constants codeRegion
  childCodeRegion initialModulus initialInverse initialBase initialExp initialOne read_limbs_of_agreement
  read_word_of_agreement)

attribute [local irreducible] powerEntry

set_option maxRecDepth 8192 in
private theorem power_extent : Crypto.Keccak256.byteLength Crypto.P256.ModPow.X86_64.instructions = 224 :=
  by decide +kernel

set_option maxRecDepth 8192 in
private theorem multiplier_fits :
    0x190 + Crypto.Keccak256.byteLength Crypto.P256.ModMul.X86_64.instructions ≤ 0x798 :=
  by decide +kernel

private theorem power_region (s : Cpu) :
    codeRegion (powBase s.rip) = regionSlice (callImage s) 0xb0 224 := by
  unfold codeRegion
  rw [power_extent]
  rfl

private theorem multiplier_region (s : Cpu) :
    childCodeRegion (powBase s.rip) =
      regionSlice (callImage s) 0x190 (Crypto.Keccak256.byteLength Crypto.P256.ModMul.X86_64.instructions) := by
  unfold childCodeRegion Crypto.P256.ModMul.X86_64.codeRegion powBase callImage regionSlice
  rw [BitVec.add_assoc]
  rfl

theorem WrapperEntry.power_target {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    canonical (powBase s.rip) = true := by
  have target := (h.powerCode.code 0 (by change 0 < Crypto.Keccak256.byteLength Crypto.P256.ModPow.X86_64.instructions; rw [power_extent]; decide)).1
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using target

private theorem image_part {s : Cpu} {r : Region} {a : Authority} (h : WrapperEntry s a)
    (offset length : Nat) (region : r = regionSlice (callImage s) offset length)
    (fits : offset + length ≤ (callImage s).bytes) :
    ∀ p, r.Contains p → (callImage s).Contains p := by
  rw [region]
  exact regionSlice_inside _ _ _ h.imageValid fits

private theorem point_part {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    ∀ p, (regionSlice (callInput s) 64 32).Contains p → (callInput s).Contains p :=
  regionSlice_inside _ _ _ h.input.extent (by change 96 ≤ 96; decide)

private theorem kept_byte {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) (p : Val)
    (shared : (callInput s).Contains p ∨ (callImage s).Contains p) :
    (powerEntry s).mem.read p = s.mem.read p := by
  apply (enter_power_replay h.live h.wrapper h.wrapperCode h.entry_data h.power_slot).keeps_unwritable
  intro write
  rcases permissions.write p write with onStack | onOutput
  · exact shared.elim (fun point => h.stackPoint p ⟨onStack, point⟩) (fun code => h.stackCode p ⟨onStack, code⟩)
  · exact shared.elim (fun point => h.outputPoint p ⟨onOutput, point⟩) (fun code => h.outputCode p ⟨onOutput, code⟩)

private theorem field_part {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    ∀ p, (fieldRecord s).Contains p → (callImage s).Contains p :=
  image_part h modulusOffset 72 rfl (by change 0x670 ≤ 0x798; decide)

private theorem exponent_part {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    ∀ p, (exponentRecord s).Contains p → (callImage s).Contains p :=
  image_part h exponentOffset 32 rfl (by change 0x798 ≤ 0x798; decide)

structure PowerInputsPreserved (s : Cpu) : Prop where
  field : initialModulus (powerEntry s) = prime
  inverse : initialInverse (powerEntry s) = 0xd838091dd2253531
  one : initialOne (powerEntry s) = 0x1000003d1
  exponent : initialExp (powerEntry s) = inverseExponent
  z : initialBase (powerEntry s) = (readLimbs s.mem ((callInput s).base + 64#64)).value

theorem WrapperEntry.power_inputs {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) (entered : PowerEntered s (powerEntry s)) :
    PowerInputsPreserved s := by
  have table := power_table_region entered
  have exp := power_exponent_region entered
  have z := power_input_slice entered
  have tableByte (p : Val) (hit : (fieldRecord s).Contains p) :=
    kept_byte h permissions p (.inr (field_part h p hit))
  have expByte (p : Val) (hit : (exponentRecord s).Contains p) :=
    kept_byte h permissions p (.inr (exponent_part h p hit))
  have zByte (p : Val) (hit : (regionSlice (callInput s) 64 32).Contains p) :=
    kept_byte h permissions p (.inl (point_part h p hit))
  have field := read_limbs_of_agreement s.mem (powerEntry s).mem (fieldRecord s) h.field.extent
    (by change 32 ≤ 72; decide) tableByte
  have inverse := read_word_of_agreement s.mem (powerEntry s).mem (fieldRecord s) h.field.extent tableByte 32
    (by change 40 ≤ 72; decide)
  have oneRegion := regionSlice_valid _ 40 32 h.field.extent (by change 72 ≤ 72; decide)
  have one := read_limbs_of_agreement s.mem (powerEntry s).mem (regionSlice (fieldRecord s) 40 32) oneRegion
    (by change 32 ≤ 32; decide)
    (fun p hit => tableByte p (regionSlice_inside _ _ _ h.field.extent (by change 72 ≤ 72; decide) p hit))
  have exponent := read_limbs_of_agreement s.mem (powerEntry s).mem (exponentRecord s) h.exponent.extent
    (by change 32 ≤ 32; decide) expByte
  have zValid := regionSlice_valid _ 64 32 h.input.extent (by change 96 ≤ 96; decide)
  have input := read_limbs_of_agreement s.mem (powerEntry s).mem (regionSlice (callInput s) 64 32) zValid
    (by change 32 ≤ 32; decide) zByte
  constructor
  · unfold initialModulus
    rw [table, field]
    exact h.fieldValue
  · unfold initialInverse
    rw [table, inverse]
    exact h.n0Value
  · unfold initialOne
    rw [table]
    change (readLimbs (powerEntry s).mem (regionSlice (fieldRecord s) 40 32).base).value = _
    rw [one]
    exact h.montOne
  · unfold initialExp
    rw [exp, exponent]
    exact h.exponentValue
  · unfold initialBase
    rw [z, input]
    rfl

def WrapperEntry.power_admission {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) : PowerAdmission (powBase s.rip) (powerEntry s) a := by
  have entered := power_entry_effect s h.live h.power_target
  have prefixRun := enter_power_replay h.live h.wrapper h.wrapperCode h.entry_data h.power_slot
  have values := h.power_inputs permissions entered
  have room := power_stack_room h entered
  have stackRegion := power_stack_slice entered
  have linkRegion := power_link_slice entered
  have resultRegion := power_result_slice entered
  have zRegion := power_input_slice entered
  have tableRegion := power_table_region entered
  have exponentRegion := power_exponent_region entered
  have stackIn : ∀ p, (stack (powerEntry s)).Contains p → (callStack s).Contains p := by
    rw [stackRegion]
    exact regionSlice_inside _ 0 176 h.stackRead.extent (by change 176 ≤ 304; decide)
  refine {
    pc := entered.pc
    live := entered.live
    code := prefixRun.keeps_code h.powerCode h.power
    child := prefixRun.keeps_code h.multiplierCode h.multiplier
    codeValid := ?_
    childValid := ?_
    codeAccess := h.powerCode
    childAccess := h.multiplierCode
    available := room.1
    stackAlignment := room.2
    source := ?_
    exponent := exponentRegion ▸ h.exponent
    config := tableRegion ▸ h.field
    result := ?_
    link := ?_
    frameRead := fun p hit => h.stackRead.read p (stackIn p hit)
    frameWrite := fun p hit => h.stackWrite.write p (stackIn p hit)
    frameInput := ?_
    frameExponent := ?_
    frameTable := ?_
    frameResult := ?_
    frameLink := ?_
    resultLink := ?_
    returnCanonical := ?_
    modulo := ?_
    reduced := ?_
    one := ?_ }
  · rw [power_region]
    exact regionSlice_valid _ _ _ h.imageValid (by change 400 ≤ 0x798; decide)
  · rw [multiplier_region]
    exact regionSlice_valid _ _ _ h.imageValid multiplier_fits
  · rw [zRegion]
    exact Readable.slice h.input _ _ (by change 96 ≤ 96; decide)
  · rw [resultRegion]
    exact Writable.slice h.stackWrite _ _ (by change 216 ≤ 304; decide)
  · rw [linkRegion]
    exact Readable.slice h.stackRead _ _ (by change 184 ≤ 304; decide)
  · rw [zRegion]
    exact disjoint_subsets h.stackPoint stackIn (point_part h)
  · rw [exponentRegion]
    exact disjoint_subsets h.stackCode stackIn (exponent_part h)
  · rw [tableRegion]
    exact disjoint_subsets h.stackCode stackIn (field_part h)
  · rw [stackRegion, resultRegion]
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change 216 ≤ 304; decide)
  · rw [stackRegion, linkRegion]
    exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by change 184 ≤ 304; decide)
  · rw [resultRegion, linkRegion]
    have separated := regionSlices_disjoint _ 176 8 184 32 h.stackRead.extent (by decide) (by change 216 ≤ 304; decide)
    exact fun p hit => separated p ⟨hit.2, hit.1⟩
  · rw [power_return_word entered]
    exact (h.wrapperCode.code 0x55 (by rw [image_extent]; decide)).1
  · rw [values.field, values.inverse]
    exact record_inverse
  · rw [values.field, values.z]
    exact h.zReduced
  · rw [values.field, values.one, record_one]

end Discv5.Imported.Secp256k1PointAffine.X86_64
