import Proofs.Discv5MsgFinishRISCV64Stores
import Proofs.Discv5MsgFinishRISCV64Spills

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put patchWord word_regs push_pc push_sp push_mem)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def spillsTrace (initial : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Access
  | 0, _ => [event base 0]
  | n + 1, fits => spillsTrace initial base n (by omega) ++
      [event base ⟨n + 1, by omega⟩ (spillSlot initial n)]

private theorem pushes {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base)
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
    let i : Fin 57 := ⟨n + 1, by omega⟩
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

private theorem push_argument (p : Placement) (s : Machine) (base : Address) (n : Nat)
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


def typeAddress (s : Machine) : Address := destination s + 24#64
def headerAddress (s : Machine) : Address := destination s + 25#64

theorem output_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (off width : Nat) (fits : off + width ≤ (output s).size) :
    Span (output s) (destination s + BitVec.ofNat 64 off) width := by
  intro j hj
  have bound := entry.outputValid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have exactAddr : (destination s + BitVec.ofNat 64 (off + j)).toNat =
      (destination s).toNat + (off + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  change (destination s).toNat ≤ _ ∧ _ < (destination s).toNat + (output s).size
  rw [exactAddr]
  omega

theorem output_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (off : Nat) (fits : off < (output s).size) (aligned : off % 8 = 0) :
    (destination s + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have bound := entry.outputValid
  have da := entry.outputAligned
  have offFit : off < 2^64 := by omega
  have sumFit : (destination s).toNat + off < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFit, Nat.mod_eq_of_lt sumFit]
  omega

theorem output_word_memory {s t : Machine} (addr value : Address) (same : s.mem = t.mem) :
    (patchWord s addr value).mem = (patchWord t addr value).mem := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s t with
  | nil => exact same
  | cons i rest ih =>
    apply ih
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [same]

def initialized (p : Placement) (s : Machine) : Machine :=
  Discv5.StoreBE.RISCV64.patchRAM
    (Discv5.Bucket.RISCV64.patchWord
      (Discv5.Bucket.RISCV64.patchWord
        (Discv5.Bucket.RISCV64.patchWord (spillMemory p s 13) (p.physical (destination s + 16#64)) 0)
        (p.physical (destination s)) 1304)
      (p.physical (destination s + 8#64)) 24)
    (p.physical (typeAddress s)) ((kind s).truncate 8)

structure HeaderReady (p : Placement) (s t : Machine) (base : Address) : Prop where
  cursor : Cursor p s base 33 t
  dst : t.regs.get? .x10 = some (headerAddress s)
  len : t.regs.get? .x11 = some (length s)
  tag : t.regs.get? .x12 = some 192#64
  scratchReg : t.regs.get? .x26 = some (scratch s)
  lengthReg : t.regs.get? .x18 = some (length s)
  messageReg : t.regs.get? .x19 = some (destination s)
  contents : t.mem = (initialized p s).mem

def prepareTrace (base : Address) (s : Machine) : List Access :=
  spillsTrace s base 13 (by decide) ++
    [event base 14, event base 15, event base 16, event base 17, event base 18,
     event base 19, event base 20, event base 21, event base 22,
     event base 23 (destination s + 16#64), event base 24, event base 25 (destination s),
     event base 26, event base 27 (destination s + 8#64), event base 28,
     event base 29 (typeAddress s), event base 30, event base 31, event base 32]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem prepare {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, BodyReplay base (link s) s (prepareTrace base s) t ∧ HeaderReady p s t base := by
  let u := pushState p s base 13
  have c14 : Cursor p s base 14 u := ⟨prologue_frame entry 13 (by decide),
    push_pc _ _ _ _, push_sp _ _ _ _, fun addr _ => congrArg (fun mem => mem[(p.physical addr).toNat]?) (push_mem p s base 13)⟩
  have a0 : u.regs.get? .x10 = some (scratch s) :=
    (push_argument _ _ _ _ _ (.inl rfl)).trans entry.contextReg
  have a1 : u.regs.get? .x11 = some (kind s) :=
    (push_argument _ _ _ _ _ (.inr (.inl rfl))).trans entry.kindReg
  have a2 : u.regs.get? .x12 = some (source s + length s) :=
    (push_argument _ _ _ _ _ (.inr (.inr (.inl rfl)))).trans entry.endReg
  have sr : Gpr.read (prepared base 14 u) .x10 = some (scratch s) := by
    simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h14, c15⟩ := c14.sumAt (j := 15) entry .x26 .zero .x10 0 (scratch s) rfl sr rfl rfl
  let t15 := writeAdvance base 14 u .x26 (0#64 + scratch s) (sitePC base 15)
  have c15' : Cursor p s base 15 t15 := c15
  have tagInput : Gpr.read (prepared base 15 t15) .x11 = some (kind s) := by
    simp (config := {decide := true}) only [t15, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h15, c16⟩ := c15'.sumAt (j := 16) entry .x9 .zero .x11 0 (kind s) rfl tagInput rfl rfl
  let t16 := writeAdvance base 15 t15 .x9 (0#64 + kind s) (sitePC base 16)
  have c16' : Cursor p s base 16 t16 := c16
  obtain ⟨h16, c17⟩ := c16'.upperAt (j := 17) entry .x17 3 rfl rfl
  let t17 := writeAdvance base 16 t16 .x17 0x3000 (sitePC base 17)
  have c17' : Cursor p s base 17 t17 := c17
  have offset17 : Gpr.read (prepared base 17 t17) .x17 = some 0x3000 := by
    simp (config := {decide := true}) only [t17, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h17, c18⟩ := c17'.addAt (j := 18) entry .x17 .x17 0x3000 (-1272) offset17 rfl rfl
  let t18 := writeAdvance base 17 t17 .x17 0x2b08 (sitePC base 18)
  have c18' : Cursor p s base 18 t18 := c18
  have context18 : Gpr.read (prepared base 18 t18) .x26 = some (scratch s) := by
    simp (config := {decide := true}) only [t18, t17, t16, t15, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  have offset18 : Gpr.read (prepared base 18 t18) .x17 = some 0x2b08 := by
    simp (config := {decide := true}) only [t18, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h18, c19⟩ := c18'.sumAt (j := 19) entry .x5 .x26 .x17 (scratch s) 0x2b08 context18 offset18 rfl rfl
  let t19 := writeAdvance base 18 t18 .x5 (source s) (sitePC base 19)
  have c19' : Cursor p s base 19 t19 := c19
  have last19 : Gpr.read (prepared base 19 t19) .x12 = some (source s + length s) := by
    simp (config := {decide := true}) only [t19, t18, t17, t16, t15, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  have source19 : Gpr.read (prepared base 19 t19) .x5 = some (source s) := by
    simp (config := {decide := true}) only [t19, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h19, c20⟩ := c19'.subAt (j := 20) entry .x18 .x12 .x5
    (source s + length s) (source s) last19 source19 rfl rfl
  let t20 := writeAdvance base 19 t19 .x18 ((source s + length s) - source s) (sitePC base 20)
  have c20' : Cursor p s base 20 t20 := c20
  obtain ⟨h20, c21⟩ := c20'.upperAt (j := 21) entry .x17 1 rfl rfl
  let t21 := writeAdvance base 20 t20 .x17 4096 (sitePC base 21)
  have c21' : Cursor p s base 21 t21 := c21
  have offset21 : Gpr.read (prepared base 21 t21) .x17 = some 4096 := by
    simp (config := {decide := true}) only [t21, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h21, c22⟩ := c21'.addAt (j := 22) entry .x17 .x17 4096 1376 offset21 rfl rfl
  let t22 := writeAdvance base 21 t21 .x17 5472 (sitePC base 22)
  have c22' : Cursor p s base 22 t22 := c22
  have context22 : Gpr.read (prepared base 22 t22) .x26 = some (scratch s) := by
    simp (config := {decide := true}) only [t22, t21, t20, t19, t18, t17, t16, t15, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  have offset22 : Gpr.read (prepared base 22 t22) .x17 = some 5472 := by
    simp (config := {decide := true}) only [t22, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h22, c23⟩ := c22'.sumAt (j := 23) entry .x19 .x26 .x17 (scratch s) 5472 context22 offset22 rfl rfl
  let t23 := writeAdvance base 22 t22 .x19 (destination s) (sitePC base 23)
  have c23' : Cursor p s base 23 t23 := c23
  have bytes : 25 ≤ (output s).size := by
    change 25 ≤ 24 + 1 + _ + _
    omega
  have dest23 : t23.regs.get? .x19 = some (destination s) := by
    simp (config := {decide := true}) only [t23, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h23, c24⟩ := c23'.storeWord (j := 24) entry .zero 0 (destination s + 16#64) (destination s)
    16 rfl dest23 rfl (output_span entry 16 8 (by omega)) (output_aligned entry 16 (by omega) (by decide)) rfl rfl
  let t24 := wordAdvance p base 23 t23 (destination s + 16#64) 0 (sitePC base 24)
  have c24' : Cursor p s base 24 t24 := c24
  obtain ⟨h24, c25⟩ := c24'.addAt (j := 25) entry .x17 .zero 0 1304 rfl rfl rfl
  let t25 := writeAdvance base 24 t24 .x17 1304 (sitePC base 25)
  have c25' : Cursor p s base 25 t25 := c25
  have dest25 : t25.regs.get? .x19 = some (destination s) := by
    simp (config := {decide := true}) only [t25, t24, t23, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  have capacity25 : Gpr.read (prepared base 25 t25) .x17 = some 1304 := by
    simp (config := {decide := true}) only [t25, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  have firstWord : Span (output s) (destination s) 8 := by
    have span := output_span entry 0 8 (by omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span
  obtain ⟨h25, c26⟩ := c25'.storeWord (j := 26) entry .x17 1304 (destination s) (destination s)
    0 capacity25 dest25 (BitVec.add_zero _) firstWord entry.outputAligned rfl rfl
  let t26 := wordAdvance p base 25 t25 (destination s) 1304 (sitePC base 26)
  have c26' : Cursor p s base 26 t26 := c26
  obtain ⟨h26, c27⟩ := c26'.addAt (j := 27) entry .x17 .zero 0 24 rfl rfl rfl
  let t27 := writeAdvance base 26 t26 .x17 24 (sitePC base 27)
  have c27' : Cursor p s base 27 t27 := c27
  have dest27 : t27.regs.get? .x19 = some (destination s) := by
    simp (config := {decide := true}) only [t27, t26, t25, t24, t23, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  have fixed27 : Gpr.read (prepared base 27 t27) .x17 = some 24 := by
    simp (config := {decide := true}) only [t27, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h27, c28⟩ := c27'.storeWord (j := 28) entry .x17 24 (destination s + 8#64) (destination s)
    8 fixed27 dest27 rfl (output_span entry 8 8 (by omega)) (output_aligned entry 8 (by omega) (by decide)) rfl rfl
  let t28 := wordAdvance p base 27 t27 (destination s + 8#64) 24 (sitePC base 28)
  have c28' : Cursor p s base 28 t28 := c28
  have dest28 : Gpr.read (prepared base 28 t28) .x19 = some (destination s) := by
    simp (config := {decide := true}) only [t28, t27, t26, t25, t24, t23, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h28, c29⟩ := c28'.addAt (j := 29) entry .x10 .x19 (destination s) 24 dest28 rfl rfl
  let t29 := writeAdvance base 28 t28 .x10 (typeAddress s) (sitePC base 29)
  have c29' : Cursor p s base 29 t29 := c29
  have type29 : t29.regs.get? .x9 = some (kind s) := by
    simp (config := {decide := true}) only [t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, t19, t18, t17, t16, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  have dest29 : t29.regs.get? .x10 = some (typeAddress s) := by
    simp (config := {decide := true}) only [t29, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  have atType : (output s).Contains (typeAddress s) := by
    have span := output_span entry 24 1 bytes 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span
  obtain ⟨h29, c30⟩ := c29'.storeKind (j := 30) entry (kind s) (typeAddress s) type29 dest29 atType rfl rfl
  let t30 := byteAdvance p base 29 t29 (typeAddress s) (kind s) (sitePC base 30)
  have c30' : Cursor p s base 30 t30 := c30
  have dest30 : Gpr.read (prepared base 30 t30) .x10 = some (typeAddress s) := by
    simp (config := {decide := true}) only [t30, t29, Discv5.StoreBE.RISCV64.patchRAM, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h30, c31⟩ := c30'.addAt (j := 31) entry .x10 .x10 (typeAddress s) 1 dest30 rfl rfl
  let t31 := writeAdvance base 30 t30 .x10 (typeAddress s + 1#64) (sitePC base 31)
  have c31' : Cursor p s base 31 t31 := c31
  have lenEq : source s + length s - source s = length s := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have typeAdvance : destination s + 24#64 + 1#64 = destination s + 25#64 := by
    rw [BitVec.add_assoc]
    rfl
  have length31 : Gpr.read (prepared base 31 t31) .x18 = some (length s) := by
    simp (config := {decide := true}) only [t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20, Discv5.StoreBE.RISCV64.patchRAM, lenEq, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs, a0, a1, a2]
  obtain ⟨h31, c32⟩ := c31'.sumAt (j := 32) entry .x11 .zero .x18 0 (length s) rfl length31 rfl rfl
  let t32 := writeAdvance base 31 t31 .x11 (0#64 + length s) (sitePC base 32)
  have c32' : Cursor p s base 32 t32 := c32
  obtain ⟨h32, c33⟩ := c32'.addAt (j := 33) entry .x12 .zero 0 192 rfl rfl rfl
  let t33 := writeAdvance base 32 t32 .x12 192 (sitePC base 33)
  have arguments : HeaderReady p s t33 base := by
    refine ⟨c33, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try solve | simp (config := {decide := true}) only [
      t33, t32, t31, t30, t29, t28, t27, t26, t25, t24, t23, t22, t21, t20,
      t19, t18, t17, t16, t15, prepared, writeAdvance, Gpr.write, read_put_other, read_put,
      BitVec.zero_add, BitVec.add_sub_cancel, wordAdvance, byteAdvance, Discv5.Bucket.RISCV64.word_regs,
      Discv5.StoreBE.RISCV64.patchRAM, typeAddress, headerAddress, typeAdvance, lenEq]
    change (((patchWord (prepared base 27 t27) (p.physical (destination s + 8#64)) 24).mem).insert
      (p.physical (typeAddress s)).toNat ((kind s).truncate 8)) = (initialized p s).mem
    unfold initialized
    apply congrArg (fun (mem : Std.ExtHashMap Nat (BitVec 8)) => mem.insert (p.physical (typeAddress s)).toNat ((kind s).truncate 8))
    apply output_word_memory
    change (patchWord (prepared base 25 t25) (p.physical (destination s)) 1304).mem = _
    apply output_word_memory
    change (patchWord (prepared base 23 t23) (p.physical (destination s + 16#64)) 0).mem = _
    apply output_word_memory
    exact push_mem p s base 13
  have path := (pushes entry 13 (by decide)).append
    (h14.append (h15.append (h16.append (h17.append (h18.append (h19.append (h20.append (h21.append
      (h22.append (h23.append (h24.append (h25.append (h26.append (h27.append (h28.append (h29.append
        (h30.append (h31.append h32))))))))))))))))))
  exact ⟨t33, path, arguments⟩

end Discv5.MsgFinish.RISCV64
