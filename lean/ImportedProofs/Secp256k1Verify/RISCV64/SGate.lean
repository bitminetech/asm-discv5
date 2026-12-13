import ImportedProofs.Secp256k1Verify.RISCV64.RGate
import ImportedProofs.Secp256k1Verify.RISCV64.SBoundPath
import ImportedProofs.Secp256k1Verify.RISCV64.ScalarMemory

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X25519.Invert.RISCV64 (observations Op)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.ModPow.RISCV64 (run read_limbs_of_agreement)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.RISCV64.Linked (Replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

def sValue (s : CPU) := (digestWords s.mem (s.reg 12 + 32#64)).value

structure STest (s t u : CPU) : Prop where
  pc : u.pc = s.pc + (if sValue s = 0 ∨ halfOrder < sValue s then 0x70e#64 else 0x36e#64)
  stack : u.reg 2 = s.reg 2 - 944#64
  verdict : u.reg 21 = 0#64
  output : u.reg 20 = s.reg 13
  hash : u.reg 18 = s.reg 11
  modulus : u.reg 25 = s.pc + 0x1820#64
  changes : ∀ p, ¬ (pointSlot s 544 32).Contains p → u.mem.cells p = t.mem.cells p
  firstScalar : (readLimbs u.mem (pointSlot s 544 32).base).value = rValue s
  secondScalar : (comparisonWords u).value = sValue s

def sLead (u : CPU) := sPrefixTrace u ++ observations sZeroGate (loadedS u)
def afterSZero (u : CPU) := run sZeroGate (loadedS u)
def afterHalfAddress (u : CPU) := run halfOrderAddress (afterSZero u)

inductive SObserved (s u : CPU) : List (List Access) → Prop where
  | zero (z : sValue s = 0) (pc : (loadedS u).pc = s.pc + 0x30e#64) : SObserved s u (sLead u)
  | nonzero (z : sValue s ≠ 0) (pc : (loadedS u).pc = s.pc + 0x30e#64)
      (next : (afterSZero u).pc = s.pc + 0x31e#64)
      (checked : (afterHalfAddress u).pc = s.pc + 0x326#64)
      (ptr : (afterHalfAddress u).reg 30 = s.pc + 0x1968#64) : SObserved s u
        ((sLead u ++ observations halfOrderAddress (afterSZero u)) ++ observations sBoundGate (afterHalfAddress u))

attribute [local irreducible] loadedS sZeroGate sBoundGate

theorem Entry.s_gate_observed {s t u : CPU} {history : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s history u)
    (lifted : LiftReturned s t) (r : RTest s t u) (range : rValue s < order) :
    ∃ v events, Replay (images s.pc) u events v ∧ STest s t v ∧ events.length ≤ 180 ∧ SObserved s u events := by
  have start : u.pc = s.pc + 0x1d6#64 := by rw [r.pc, if_pos range]
  obtain ⟨lead, decoded⟩ := h.read_s_stage past start r.stack r.signature
  let w := loadedS u
  let z := run sZeroGate w
  obtain ⟨tested, gate⟩ := h.check_zero_s (past.append lead) decoded.pc
  have savedR : w.mem = writeLimbs t.mem (pointSlot s 544 32).base (comparisonWords u) := by
    rw [decoded.memory, r.memory, point_slot_base, r.stack]
  have writeApart : ∀ p, ¬ (pointSlot s 544 32).Contains p → w.mem.cells p = t.mem.cells p := by
    intro p away
    rw [savedR]
    exact h.scalar_store_frame t.mem 544 (comparisonWords u) p (by decide) away
  have fits : 1536 + 32 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have frame : ∀ p, ¬ (stack s).Contains p → w.mem.cells p = s.mem.cells p := by
    intro p away
    exact (writeApart p (fun hit => away (regionSlice_inside (stack s) 1536 32 h.stackRead.extent fits p hit))).trans
      (h.lift_return_outside lifted p away)
  have readS : (comparisonWords w).value = sValue s := by
    have keep := digest_preserved s.mem w.mem (signature s) h.signatureValid 32
      (by change _ ≤ 64; decide) (fun p hit => frame p (fun stk => h.stackSignature p ⟨stk,hit⟩))
    rw [decoded.scalar]
    exact congrArg Crypto.P256.ModAdd.Words.value keep
  have rAt : (readLimbs w.mem (pointSlot s 544 32).base).value = rValue s := by
    rw [savedR, read_written_scalar, r.scalar]
  have enterKeep (reg : Reg) (a14 : 14#5 ≠ reg) (a15 : 15#5 ≠ reg) (a16 : 16#5 ≠ reg)
      (a17 : 17#5 ≠ reg) (a31 : reg ≠ 31#5) (a5 : reg ≠ 5#5) : z.reg reg = u.reg reg :=
    (gate.registers reg a5).trans (decoded.preserved reg a14 a15 a16 a17 a31)
  have zWords : comparisonWords z = comparisonWords w := by
    unfold comparisonWords
    rw [gate.registers 14 (by decide), gate.registers 15 (by decide),
      gate.registers 16 (by decide), gate.registers 17 (by decide)]
  have done : (comparisonWords z).value = sValue s := by rw [zWords, readS]
  by_cases zero : sValue s = 0
  · have target : z.pc = s.pc + (if sValue s = 0 ∨ halfOrder < sValue s then 0x70e#64 else 0x36e#64) := by
      rw [gate.pc, readS, if_pos zero, if_pos (Or.inl zero)]
    refine ⟨z, _, lead.append tested,
      ⟨target, ?_, ?_, ?_, ?_, ?_, ?_, ?_, done⟩, ?_, SObserved.zero zero decoded.pc⟩
    · exact (enterKeep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.stack
    · exact (enterKeep 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.verdict
    · exact (enterKeep 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.output
    · exact (enterKeep 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.hash
    · exact (enterKeep 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.modulus
    · change ∀ p, ¬ (pointSlot s 544 32).Contains p → (run sZeroGate w).mem.cells p = t.mem.cells p
      rw [gate.memory]
      exact writeApart
    · change (readLimbs (run sZeroGate w).mem (pointSlot s 544 32).base).value = rValue s
      rw [gate.memory]
      exact rAt
    · simp only [sPrefixTrace, List.length_append, observations_length]
      unfold sZeroGate
      decide +kernel
  have next : z.pc = s.pc + 0x31e#64 := by rw [gate.pc, readS, if_neg zero]
  let seen := (past.append lead).append tested
  obtain ⟨pointer, ptrPC, ptr, linkReg, linkMem⟩ := h.half_order_pointer seen next
  let v := run halfOrderAddress z
  let q := run sBoundGate v
  obtain ⟨compared, final⟩ := h.check_s_bound (seen.append pointer) ptrPC ptr
  have vWords : comparisonWords v = comparisonWords z := by
    unfold comparisonWords
    rw [linkReg 14 (by decide), linkReg 15 (by decide), linkReg 16 (by decide), linkReg 17 (by decide)]
  have qWords : comparisonWords q = comparisonWords v := by
    unfold comparisonWords
    rw [final.registers 14 (by decide) (by decide) (by decide) (by decide),
      final.registers 15 (by decide) (by decide) (by decide) (by decide),
      final.registers 16 (by decide) (by decide) (by decide) (by decide),
      final.registers 17 (by decide) (by decide) (by decide) (by decide)]
  have table : (halfOrderWordsAt v).value = halfOrder := by
    let slot := regionSlice (linked s) 0x1968 32
    have fits : 0x1968 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
    have same := read_limbs_of_agreement s.mem w.mem slot (regionSlice_valid _ _ _ h.imageRead.extent fits)
      (by change 32 ≤ 32; decide) (fun p hit => frame p
      (fun stk => h.stackImage p ⟨stk, regionSlice_inside _ _ _ h.imageRead.extent fits p hit⟩))
    have form : halfOrderWordsAt v = readLimbs w.mem slot.base := by
      unfold halfOrderWordsAt readLimbs
      rw [ptr, linkMem, gate.memory]
      rfl
    rw [form, same]
    exact curve.halfOrderValue
  have qMem : q.mem = w.mem := final.memory.trans (linkMem.trans gate.memory)
  have qKeep (reg : Reg) (a5 : reg ≠ 5#5) (a6 : reg ≠ 6#5) (a7 : reg ≠ 7#5) (a28 : reg ≠ 28#5)
      (a30 : reg ≠ 30#5) (a14 : 14#5 ≠ reg) (a15 : 15#5 ≠ reg) (a16 : 16#5 ≠ reg)
      (a17 : 17#5 ≠ reg) (a31 : reg ≠ 31#5) : q.reg reg = u.reg reg :=
    (final.registers reg a5 a6 a7 a28).trans ((linkReg reg a30).trans (enterKeep reg a14 a15 a16 a17 a31 a5))
  refine ⟨q, _, ((lead.append tested).append pointer).append compared,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, SObserved.nonzero zero decoded.pc next ptrPC ptr⟩
  · rw [final.pc, table, vWords, done]
    simp [zero]
  · exact (qKeep 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.stack
  · exact (qKeep 21 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.verdict
  · exact (qKeep 20 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.output
  · exact (qKeep 18 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.hash
  · exact (qKeep 25 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.modulus
  · simpa only [qMem] using writeApart
  · simpa only [qMem] using rAt
  · rw [qWords, vWords, done]
  · simp only [sPrefixTrace, List.length_append, observations_length]
    unfold sZeroGate sBoundGate
    decide +kernel

theorem Entry.s_gate {s t u : CPU} {history : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s history u)
    (lifted : LiftReturned s t) (r : RTest s t u) (range : rValue s < order) :
    ∃ v events, Replay (images s.pc) u events v ∧ STest s t v ∧ events.length ≤ 180 := by
  obtain ⟨out,events,path,effect,bound,_⟩ := h.s_gate_observed curve past lifted r range
  exact ⟨out,events,path,effect,bound⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
