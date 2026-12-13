import ImportedProofs.Secp256k1PointAdd.X86_64.Call
import Proofs.P256ModMul.X86Access

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (DataByte savedReg)
open Crypto.P256.ModAdd.X86_64 (Windows readLimbs)
open Crypto.P256.ModMul.X86_64 (CallGrants initialModulus initialInverse initialLeft initialRight)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

theorem window_in_region {region : Region} (valid : region.Valid) {off width : Nat}
    (fits : off + width ≤ region.bytes) {write : Bool} {p : Val}
    (seen : DataByte ⟨write, region.base + BitVec.ofNat 64 off, width⟩ p) :
    region.Contains p := by
  obtain ⟨i, hi, rfl⟩ := seen
  change i < width at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem Readable.window {a : Authority} {r : Region} (readable : Readable a r)
    (valid : r.Valid) (off width : Nat) (fits : off + width ≤ r.bytes) :
    DataPermitted a ⟨false, r.base + BitVec.ofNat 64 off, width⟩ :=
  fun p seen => readable p (window_in_region valid fits seen)

theorem Writable.window {a : Authority} {r : Region} (writable : Writable a r)
    (valid : r.Valid) (off width : Nat) (fits : off + width ≤ r.bytes) :
    DataPermitted a ⟨true, r.base + BitVec.ofNat 64 off, width⟩ :=
  fun p seen => writable p (window_in_region valid fits seen)

theorem slot_read {base : Val} (inv : Invocation base) (slot : Slot) :
    Readable inv.authority (stackSlot inv.cpu slot) :=
  fun p hp => inv.stackRead p (slot_within inv.stackValid slot p hp)

theorem slot_write {base : Val} (inv : Invocation base) (slot : Slot) :
    Writable inv.authority (stackSlot inv.cpu slot) :=
  fun p hp => inv.stackWrite p (slot_within inv.stackValid slot p hp)

def argument (entry : Cpu) (base : Val) : Operand → Region
  | .localSlot slot => stackSlot entry slot
  | .b3 => b3 base

theorem argument_valid {base : Val} (inv : Invocation base) (op : Operand) :
    (argument inv.cpu base op).Valid := by
  cases op with
  | localSlot slot => exact slot_valid inv.stackValid slot
  | b3 => exact inv.b3Valid

theorem argument_width (entry : Cpu) (base : Val) (op : Operand) :
    (argument entry base op).bytes = 32 := by cases op <;> rfl

theorem argument_read {base : Val} (inv : Invocation base) (op : Operand) :
    Readable inv.authority (argument inv.cpu base op) := by
  cases op with
  | localSlot slot => exact slot_read inv slot
  | b3 => exact inv.b3Read

structure BodyState {base : Val} (inv : Invocation base) (s : Cpu) (pc : Val) : Prop where
  pcAt : s.rip = pc
  live : s.ms = none
  stackAt : s.regs.get .rsp = inv.cpu.regs.get .rsp - 504#64
  destinationAt : s.regs.get .rbx = inv.cpu.regs.get .rdi
  modulusAt : s.regs.get .r15 = (modulus base).base
  b3At : s.regs.get .r14 = (b3 base).base
  readonly : ∀ p, ¬ (stack inv.cpu).Contains p → s.mem.read p = inv.cpu.mem.read p

theorem operand_address {base : Val} {inv : Invocation base} {s : Cpu} {pc : Val}
    (h : BodyState inv s pc) (operand : Operand) :
    operandPointer s operand = (argument inv.cpu base operand).base := by
  cases operand with
  | localSlot slot => rw [operandPointer, argument, slot_base, h.stackAt]
  | b3 => exact h.b3At

theorem target_canonical {base : Val} (inv : Invocation base) (op : Operation) :
    canonical (imageAddress base (.child op)) = true := by
  have length (k : Operation) : 0 < Crypto.Keccak256.byteLength (imageBytes (.child k)) := by
    cases k <;> decide +kernel
  have target := (inv.code (.child op) |>.code 0 (length op)).1
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using target

theorem child_link_canonical {base : Val} (inv : Invocation base) (stage : Stage) (offset : Nat)
    (member : (stage, offset) ∈ stageSites) :
    canonical (continueAt base offset) = true := by
  have lengths : stageSites.all (fun item => decide (item.2 + 5 < 1439)) = true := by decide +kernel
  have fit := of_decide_eq_true (List.all_eq_true.mp lengths (stage, offset) member)
  apply (inv.code .wrapper |>.code (offset + 5) ?_).1
  rw [imageBytes, image_extent]
  exact fit

structure InCall {base : Val} (inv : Invocation base) (stage : Stage) (t : Cpu) : Prop where
  stack : mulStack t = nested inv.cpu
  result : resultRegion t = stackSlot inv.cpu stage.result
  left : t.regs.get .rsi = (argument inv.cpu base stage.left).base
  right : t.regs.get .rdx = (argument inv.cpu base stage.right).base
  table : t.regs.get .rcx = (modulus base).base

theorem call_regions {base : Val} {inv : Invocation base} {s t : Cpu} {pc : Val}
    {stage : Stage} {offset : Nat} (h : BodyState inv s pc) (called : Called stage base offset s t) :
    InCall inv stage t := by
  constructor
  · apply child_stack
    rw [called.stack, h.stackAt, BitVec.sub_sub]
    rfl
  · unfold resultRegion Crypto.P256.ModAdd.X86_64.resultRegion
    rw [called.output, h.stackAt]
    exact congrArg (fun p => Region.mk p 32) (slot_base _ _).symm
  · exact called.left.trans (operand_address h stage.left)
  · exact called.right.trans (operand_address h stage.right)
  · exact called.modulus.trans h.modulusAt

theorem nested_valid {base : Val} (inv : Invocation base) : (nested inv.cpu).Valid :=
  regionSlice_valid _ _ _ inv.stackValid (by decide : 0 + 56 ≤ 560)

theorem nested_within {base : Val} (inv : Invocation base) (p : Val) :
    (nested inv.cpu).Contains p → (stack inv.cpu).Contains p :=
  regionSlice_inside _ _ _ inv.stackValid (by decide : 0 + 56 ≤ 560) p

theorem InCall.grants {base : Val} {inv : Invocation base} {stage : Stage} {t : Cpu}
    (c : InCall inv stage t) : CallGrants inv.authority t ∧ Windows inv.authority t := by
  have lhs (off width : Nat) (fits : off + width ≤ 32) :
      DataPermitted inv.authority ⟨false, t.regs.get .rsi + BitVec.ofNat 64 off, width⟩ := by
    rw [c.left]
    exact (argument_read inv _).window (argument_valid inv _) off width (by rwa [argument_width])
  have rhs (off width : Nat) (fits : off + width ≤ 32) :
      DataPermitted inv.authority ⟨false, t.regs.get .rdx + BitVec.ofNat 64 off, width⟩ := by
    rw [c.right]
    exact (argument_read inv _).window (argument_valid inv _) off width (by rwa [argument_width])
  have table (off width : Nat) (fits : off + width ≤ 40) :
      DataPermitted inv.authority ⟨false, t.regs.get .rcx + BitVec.ofNat 64 off, width⟩ := by
    rw [c.table]
    exact inv.modulusRead.window inv.modulusValid off width fits
  have dest : t.regs.get .rdi = (stackSlot inv.cpu stage.result).base := congrArg Region.base c.result
  have store (off width : Nat) (fits : off + width ≤ 32) :
      DataPermitted inv.authority ⟨true, t.regs.get .rdi + BitVec.ofNat 64 off, width⟩ := by
    rw [dest]
    exact (slot_write inv _).window (slot_valid inv.stackValid _) off width fits
  have load (off : Nat) (fits : off + 8 ≤ 32) :
      DataPermitted inv.authority ⟨false, t.regs.get .rdi + BitVec.ofNat 64 off, 8⟩ := by
    rw [dest]
    exact (slot_read inv _).window (slot_valid inv.stackValid _) off 8 fits
  have scratch : savedBase t = (nested inv.cpu).base := congrArg Region.base c.stack
  have scratchRead : Readable inv.authority (nested inv.cpu) :=
    fun p hit => inv.stackRead p (nested_within inv p hit)
  have scratchWrite : Writable inv.authority (nested inv.cpu) :=
    fun p hit => inv.stackWrite p (nested_within inv p hit)
  have ret (off : Nat) (fits : off + 8 ≤ 8) :
      DataPermitted inv.authority ⟨false, t.regs.get .rsp + BitVec.ofNat 64 off, 8⟩ := by
    have address := congrArg Region.base (nested_link t)
    change t.regs.get .rsp = (mulStack t).base + 48#64 at address
    rw [address, c.stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact scratchRead.window (nested_valid inv) (48 + off) 8 (by change 48 + off + 8 ≤ 56; omega)
  constructor
  · refine ⟨lhs, rhs, table, store, ?_, ?_, ?_⟩
    · intro off fits
      rw [scratch]
      exact scratchRead.window (nested_valid inv) off 8 (by change off + 8 ≤ 56; omega)
    · intro off fits
      rw [scratch]
      exact scratchWrite.window (nested_valid inv) off 8 (by change off + 8 ≤ 56; omega)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using ret 0 (by decide)
  · exact ⟨fun off h => store off 8 h, load, fun off h => lhs off 8 h,
      fun off h => rhs off 8 h, fun off h => table off 8 (by omega), ret⟩



theorem argument_separate {base : Val} (inv : Invocation base) (op : Operand) :
    (nested inv.cpu).Disjoint (argument inv.cpu base op) := by
  cases op with
  | localSlot slot => exact child_slot_apart inv.stackValid slot
  | b3 =>
    intro p hp
    exact inv.stackB3 p ⟨nested_within inv p hp.1, hp.2⟩

private theorem sameReadLimbs (m : Mem) (p : Val) :
    Crypto.P256.ModMul.X86_64.readLimbs m p = readLimbs m p := by
  simp [readLimbs, Crypto.P256.ModMul.X86_64.readLimbs, Crypto.X86_64.byteView_read64]

theorem call_argument_value {base : Val} {inv : Invocation base} {s t : Cpu}
    {stage : Stage} {offset : Nat} (called : Called stage base offset s t)
    (c : InCall inv stage t) (op : Operand) :
    ValueAt t.mem (argument inv.cpu base op).base =
      ValueAt s.mem (argument inv.cpu base op).base := by
  have same := read_value_agree (argument_valid inv op) 0 (by rw [argument_width])
    (fun p hp => called.kept (c.stack ▸ nested_valid inv) p
      (fun hit => argument_separate inv op p ⟨c.stack ▸ hit, hp⟩))
  simpa using same

theorem InCall.fieldAccess {base : Val} {inv : Invocation base} {s t : Cpu} {pc : Val}
    {stage : Stage} {offset : Nat} (h : BodyState inv s pc)
    (member : (stage, offset) ∈ stageSites)
    (called : Called stage base offset s t) (c : InCall inv stage t)
    (left : ValueAt s.mem (argument inv.cpu base stage.left).base < prime)
    (right : ValueAt s.mem (argument inv.cpu base stage.right).base < prime) :
    FieldAccess t := by
  have stackValid : (mulStack t).Valid := c.stack ▸ nested_valid inv
  have resultValid : (resultRegion t).Valid := c.result ▸ slot_valid inv.stackValid stage.result
  have resultApart : (mulStack t).Disjoint (resultRegion t) := by
    rw [c.stack, c.result]
    exact child_slot_apart inv.stackValid stage.result
  have modOutside (p : Val) (hp : (modulus base).Contains p) : ¬ (mulStack t).Contains p := by
    rw [c.stack]
    exact fun hit => inv.stackModulus p ⟨nested_within inv p hit, hp⟩
  have modulusKept (p : Val) (hp : (modulus base).Contains p) :
      t.mem.read p = inv.cpu.mem.read p :=
    (called.kept stackValid p (modOutside p hp)).trans
      (h.readonly p (fun hit => inv.stackModulus p ⟨hit, hp⟩))
  have modValue : ValueAt t.mem (t.regs.get .rcx) = prime := by
    rw [c.table]
    have eq := read_value_agree inv.modulusValid 0 (by decide : 0 + 32 ≤ 40) modulusKept
    simpa using (show ValueAt t.mem ((modulus base).base + 0#64) = prime from
      eq.trans (by simpa using inv.modulusValue))
  let pushed := Crypto.HMACSHA256.X86_64.pushedMemory t 6
  have pushedKept (p : Val) (hp : ¬ (mulStack t).Contains p) : pushed.read p = t.mem.read p := by
    have outside := caller_outside_delta _ stackValid p hp
    exact Crypto.P256.ModMul.X86_64.pushed_byte t p ((by decide : 48 ≤ 56).trans outside)
  have pushMod (p : Val) (hit : (modulus base).Contains p) : pushed.read p = t.mem.read p :=
    pushedKept p (modOutside p hit)
  have pushArg (op : Operand) :
      ValueAt pushed (argument inv.cpu base op).base =
        ValueAt t.mem (argument inv.cpu base op).base := by
    have eq := read_value_agree (argument_valid inv op) 0 (by rw [argument_width])
      (fun p hit => pushedKept p (by rw [c.stack]; exact fun hs => argument_separate inv op p ⟨hs, hit⟩))
    simpa using eq
  refine ⟨called.live, ?_, stackValid, resultValid, resultApart, ?_, ?_, modValue,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [called.return_word]
    exact child_link_canonical inv stage offset member
  · intro i
    rw [c.table]
    apply caller_outside_delta _ resultValid
    intro hit
    have tableByte := caller_region_contains_offset _ inv.modulusValid i.val
      (by change i.val < 40; omega)
    exact inv.stackModulus _ ⟨slot_within inv.stackValid stage.result _ (c.result ▸ hit), tableByte⟩
  · intro i
    apply caller_outside_delta _ resultValid
    intro hit
    have linkValid : (⟨t.regs.get .rsp, 8⟩ : Region).Valid := by
      rw [nested_link]
      exact regionSlice_valid _ _ _ stackValid (by decide : 48 + 8 ≤ 56)
    have linkByte := caller_region_contains_offset _ linkValid i.val i.isLt
    apply resultApart _ ⟨?_, hit⟩
    rw [nested_link t] at linkByte
    rw [← congrArg Region.base (nested_link t)] at linkByte
    exact regionSlice_inside _ 48 8 stackValid (by decide : 48 + 8 ≤ 56) _ linkByte
  · unfold initialInverse
    rw [c.table]
    have push := read_word_of_agreement t.mem pushed (modulus base) inv.modulusValid pushMod 32
      (by decide : 32 + 8 ≤ 40)
    have orig := read_word_of_agreement inv.cpu.mem t.mem (modulus base) inv.modulusValid modulusKept 32
      (by decide : 32 + 8 ≤ 40)
    rw [push, orig, inv.inverseValue]
    rfl
  · unfold initialModulus
    rw [sameReadLimbs, c.table]
    have same := read_value_agree inv.modulusValid 0 (by decide : 0 + 32 ≤ 40) pushMod
    exact (by simpa using same : ValueAt pushed (modulus base).base = ValueAt t.mem (modulus base).base).trans
      (by simpa only [c.table] using modValue)
  · unfold initialLeft
    rw [sameReadLimbs, c.left]
    exact pushArg stage.left
  · unfold initialRight
    rw [sameReadLimbs, c.right]
    exact pushArg stage.right
  · rw [c.left, call_argument_value called c]
    exact left
  · rw [c.right, call_argument_value called c]
    exact right

end Discv5.Imported.Secp256k1PointAdd.X86_64
