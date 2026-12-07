import Proofs.Discv5EmitRecordRISCV64Scalar
import Proofs.Discv5EmitRecordRISCV64Spills

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access observe savedGpr saved_put word_regs push_pc push_sp push_mem executeScalar view)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def spillsTrace (initial : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Access
  | 0, _ => [event base 0]
  | n + 1, fits => spillsTrace initial base n (by omega) ++
      [event base ⟨n + 1, by omega⟩ (spillSlot initial n)]

theorem pushes {p : Placement} {initial : Machine} {actual : Nat} {base : Address} (entry : Entry p actual initial base)
    (n : Nat) (fits : n ≤ 13) :
    BodyReplay base (link initial) initial (spillsTrace initial base n fits) (pushState p initial base n) := by
  induction n with
  | zero =>
    have path := allocate_stack entry
    have obs : event base 0 = observed initial base (siteAt 0) := by
      unfold event sitePC observed
      change observe (base + 0#64) (siteAt 0) 0 = observe base (siteAt 0) 0
      rw [BitVec.add_zero]
    change BodyReplay base (link initial) initial [event base 0] (allocation initial base)
    rw [obs]
    exact path
  | succ n ih =>
    let i : Fin 42 := ⟨n + 1, by omega⟩
    have fit : n < 13 := by omega
    obtain ⟨off, _, op⟩ := spill_opcode n fit i rfl
    have pcEq : sitePC base i = slotPC base n := by
      unfold sitePC
      rw [off]
      rfl
    have addr : effectiveAddress (pushState p initial base n) (siteAt i) = spillSlot initial n := by
      unfold effectiveAddress
      rw [op]
      change ((pushState p initial base n).regs.get? .x2).getD 0 +
        (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
      rw [push_sp]
      change (stack initial).base + (BitVec.ofNat 12 (8 * n)).signExtend 64 =
        (stack initial).base + BitVec.ofNat 64 (8 * n)
      congr 1
      have noSign : (BitVec.ofNat 12 (8 * n)).msb = false := by
        apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false noSign]
      exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
    have next := spill_one entry n fit
    change BodyReplay base (link initial) _ [observed _ (slotPC base n) (siteAt i)] _ at next
    have eventEq : observed (pushState p initial base n) (slotPC base n) (siteAt i) =
        event base i (spillSlot initial n) := by
      simp only [observed, addr, event, pcEq]
    rw [eventEq] at next
    exact (ih (by omega)).append next

theorem push_argument (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (input : r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  rcases input with rfl | rfl | rfl | rfl
  all_goals
    induction n with
    | zero => simp (config := {decide := true}) only [pushState, Discv5.Bucket.RISCV64.pushState,
        allocation, Discv5.Bucket.RISCV64.allocation, read_put_other]
    | succ n ih =>
      simp (config := {decide := true}) only [pushState, Discv5.Bucket.RISCV64.pushState, read_put_other,
        word_regs, ih]

def afterSave (p : Placement) (s : Machine) (base : Address) : Machine := pushState p s base 13

def savedScratch (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 14 (afterSave p s base) .x26 (Discv5.Action.RISCV64.argScratch s) (sitePC base 15)

def readContext (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 15 (savedScratch p s base) .x9 (stateAddress p s) (sitePC base 16)

def readLength (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 16 (readContext p s base) .x18 (lengthWord p s) (sitePC base 17)

def roomWithPadding (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 17 (readLength p s base) .x12 (lengthWord p s + 31#64) (sitePC base 18)

def actionSize (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 18 (roomWithPadding p s base) .x12 (BitVec.ofNat 64 (allocationSize p s)) (sitePC base 19)

def actionArguments (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 19 (actionSize p s base) .x11 kind (sitePC base 20)

def prepareTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  spillsTrace s base 13 (by decide) ++
    [event base 14, event base 15 (stateField s), event base 16 (lengthField p s),
      event base 17, event base 18, event base 19]

private theorem size_mask (n : Fin 301) :
    (BitVec.ofNat 64 n.val + 31#64) &&& (-8#64) = BitVec.ofNat 64 (length n.val) := by
  have all : ∀ i : Fin 301,
      (BitVec.ofNat 64 i.val + 31#64) &&& (-8#64) = BitVec.ofNat 64 (length i.val) := by decide +kernel
  exact all n

theorem allocation_word {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) :
    (lengthWord p s + 31#64) &&& (-8#64) = BitVec.ofNat 64 (allocationSize p s) := by
  have bound := entry.lengthLimit
  have small : cachedLength p s < 301 := by
    change cachedLength p s ≤ 300 at bound
    omega
  have native : BitVec.ofNat 64 (cachedLength p s) = lengthWord p s := by
    rw [cachedLength, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simpa only [native] using size_mask ⟨cachedLength p s, small⟩

theorem context_span {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : Span (stateLoan s) (stateField s) 8 := by
  simpa only [BitVec.add_zero] using bounded_span entry.stateValid (off := 0) (n := 8) (by decide : 0 + 8 ≤ 8)

theorem length_span {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : Span (lengthLoan p s) (lengthField p s) 8 := by
  simpa only [BitVec.add_zero] using bounded_span entry.lengthValid (off := 0) (n := 8) (by decide : 0 + 8 ≤ 8)

theorem prepare {p : Placement} {s : Machine} {actual : Nat} {base : Address} (entry : Entry p actual s base) :
    BodyReplay base (link s) s (prepareTrace p s base) (actionArguments p s base) ∧
    Cursor p s base 20 (actionArguments p s base) := by
  have c14 : Cursor p s base 14 (afterSave p s base) :=
    ⟨prologue_frame entry 13 (by decide), push_pc p s base 13, push_sp p s base 13, push_mem p s base 13⟩
  have arg : Gpr.x10.read (prepared base 14 (afterSave p s base)) =
      some (Discv5.Action.RISCV64.argScratch s) := by
    simp only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC), afterSave,
      push_argument _ _ _ _ _ (.inl rfl), entry.scratchReg]
  obtain ⟨a, c15⟩ := c14.sumAt (j := 15) entry .x26 .zero .x10 0 _ rfl arg rfl rfl
  rw [show (0 : Address) + Discv5.Action.RISCV64.argScratch s = Discv5.Action.RISCV64.argScratch s by exact BitVec.zero_add _] at a c15
  change Cursor p s base 15 (savedScratch p s base) at c15
  have ctx : Gpr.x26.read (prepared base 15 (savedScratch p s base)) = some (Discv5.Action.RISCV64.argScratch s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, savedScratch, writeAdvance, Gpr.write, read_put_other, read_put]
  have ctxAligned : (stateField s).toNat % 8 = 0 := by
    change (Discv5.Action.RISCV64.argScratch s + 8#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    have known := entry.scratchAligned
    change ((Discv5.Action.RISCV64.argScratch s).toNat + 8) % 2^64 % 8 = 0
    omega
  have ctxAt : observed (savedScratch p s base) (sitePC base 15) (siteAt 15) = event base 15 (stateField s) := by
    have reg : (savedScratch p s base).regs.get? .x26 = some (Discv5.Action.RISCV64.argScratch s) := by
      simpa only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x26 ≠ .nextPC)] using ctx
    unfold observed event
    congr 1
    change ((savedScratch p s base).regs.get? .x26).getD 0 + 8#64 = _
    rw [reg]
    rfl
  obtain ⟨b, c16⟩ := c15.loadAt (j := 16) entry .x9 .x26 _ 8 (stateField s) rfl ctx
    (fun i hi => .inr (.inl (context_span entry i hi))) ctxAligned rfl rfl ctxAt
  change Cursor p s base 16 (readContext p s base) at c16
  have root : Gpr.x9.read (prepared base 16 (readContext p s base)) = some (stateAddress p s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, readContext, writeAdvance, Gpr.write, read_put_other, read_put]
  have lenAt : observed (readContext p s base) (sitePC base 16) (siteAt 16) = event base 16 (lengthField p s) := by
    have reg : (readContext p s base).regs.get? .x9 = some (stateAddress p s) := by
      simpa only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)] using root
    unfold observed event
    congr 1
    change ((readContext p s base).regs.get? .x9).getD 0 + 184#64 = _
    rw [reg]
    rfl
  obtain ⟨c, c17⟩ := c16.loadAt (j := 17) entry .x18 .x9 _ 184 (lengthField p s) rfl root
    (fun i hi => .inr (.inr (.inl (length_span entry i hi)))) entry.lengthAligned rfl rfl lenAt
  change Cursor p s base 17 (readLength p s base) at c17
  have n : Gpr.x18.read (prepared base 17 (readLength p s base)) = some (lengthWord p s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, readLength, writeAdvance, Gpr.write, read_put_other, read_put]
  obtain ⟨d, c18⟩ := c17.addAt (j := 18) entry .x12 .x18 _ 31 n rfl rfl
  change Cursor p s base 18 (roomWithPadding p s base) at c18
  let before := prepared base 18 (roomWithPadding p s base)
  have size : Gpr.x12.read before = some (lengthWord p s + 31#64) := by
    simp (config := {decide := true}) only [before, Gpr.read, prepared, roomWithPadding, writeAdvance, Gpr.write,
      read_put_other, read_put]
  have write : (wX_bits (.Regidx 12) ((lengthWord p s + 31#64) &&& (-8#12).signExtend 64)).run before =
      .ok () (Gpr.x12.write before (BitVec.ofNat 64 (allocationSize p s))) := by
    change (wX_bits (.Regidx 12) ((lengthWord p s + 31#64) &&& (-8#64))).run before = _
    rw [allocation_word entry]
    exact Gpr.run_write _ .x12 _
  have mask : (executeScalar (siteAt 18).scalar).run before =
      .ok (.Retire_Success ()) (Gpr.x12.write before (BitVec.ofNat 64 (allocationSize p s))) :=
    Discv5.ENRTextDecode.RISCV64.andi_execute _ _ _ _ (Gpr.run_read before .x12 _ size) write
  obtain ⟨e, c19⟩ := c18.writeAt (j := 19) entry .x12 _ 0 mask rfl rfl
  change Cursor p s base 19 (actionSize p s base) at c19
  obtain ⟨f, c20⟩ := c19.addAt (j := 20) entry .x11 .zero 0 5 rfl rfl rfl
  exact ⟨(pushes entry 13 (by decide)).append (a.append (b.append (c.append (d.append (e.append f))))), c20⟩

end Discv5.EmitRecord.RISCV64
