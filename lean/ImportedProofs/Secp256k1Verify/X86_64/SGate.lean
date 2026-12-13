import ImportedProofs.Secp256k1Verify.X86_64.RGate
import ImportedProofs.Secp256k1Verify.X86_64.SBoundPath
import ImportedProofs.Secp256k1Verify.X86_64.ScalarMemory

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs writeLimbs)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

def sValue (s : Cpu) := (digestWords (byteView s.mem) (s.regs.get .rdx + 32#64)).value

structure STest (s t u : Cpu) : Prop where
  pc : u.rip = s.rip + (if sValue s = 0 ∨ halfOrder < sValue s then 0x453#64 else 0xff#64)
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp - 888#64
  verdict : u.regs.get .rbp = 0#64
  output : u.regs.get .rbx = s.regs.get .rcx
  hash : u.regs.get .r13 = s.regs.get .rsi
  modulus : u.regs.get .r15 = s.rip + 0x1830#64
  changes : ∀ p, ¬ (pointSlot s 544 32).Contains p → u.mem.read p = t.mem.read p
  firstScalar : (readLimbs u.mem (pointSlot s 544 32).base).value = rValue s
  secondScalar : (words u).value = sValue s

def sLead (u : Cpu) := sPrefixTrace u ++ parentTrace sZeroGate (loadedS u)
def afterSZero (u : Cpu) := execute sZeroGate (loadedS u)
def afterHalfAddress (u : Cpu) := step halfOrderAddress (afterSZero u)

inductive SObserved (s u : Cpu) : List Event → Prop where
  | zero (z : sValue s = 0) (pc : (loadedS u).rip = s.rip + 0xc5#64)
      (live : (loadedS u).ms = none) : SObserved s u (sLead u)
  | nonzero (z : sValue s ≠ 0) (pc : (loadedS u).rip = s.rip + 0xc5#64)
      (live : (loadedS u).ms = none)
      (next : (afterSZero u).rip = s.rip + 0xd7#64) (nextLive : (afterSZero u).ms = none)
      (checked : (afterHalfAddress u).rip = s.rip + 0xde#64)
      (ptr : (afterHalfAddress u).regs.get .rdx = s.rip + 0x1978#64)
      (ready : (afterHalfAddress u).ms = none) : SObserved s u
        ((sLead u ++ parentTrace [halfOrderAddress] (afterSZero u)) ++ parentTrace sBoundGate (afterHalfAddress u))

theorem Entry.s_gate_observed {s t u : Cpu} {a : Authority} {history : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (family s.rip) a s history u)
    (lifted : LiftReturned s t) (r : RTest s t u) (range : rValue s < order) :
    ∃ v events, LinkedReplay (family s.rip) a u events v ∧ STest s t v ∧ events.length ≤ 28 ∧ SObserved s u events := by
  let root := h.executable .verify
  have start : u.rip = s.rip + 0x89#64 := by rw [r.pc, if_pos range]
  obtain ⟨lead, decoded⟩ := h.read_s_stage start r.live r.stack r.signature
    (past.keeps_code root (h.code .verify))
  let w := loadedS u
  let z := execute sZeroGate w
  obtain ⟨tested, gate⟩ := h.check_zero_s decoded.pc decoded.live
    ((past.append lead).keeps_code root (h.code .verify))
  have savedR : w.mem = writeLimbs t.mem (pointSlot s 544 32).base (words u) := by
    rw [decoded.memory, r.memory, point_slot_base, r.stack]
  have writeApart : ∀ p, ¬ (pointSlot s 544 32).Contains p → w.mem.read p = t.mem.read p := by
    intro p away
    rw [savedR]
    exact h.scalar_store_frame t.mem 544 (words u) p (by decide) away
  have fits : 920 + 544 + 32 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have frame : ∀ p, ¬ (stack s).Contains p → w.mem.read p = s.mem.read p := by
    intro p away
    exact (writeApart p (fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent fits p hit))).trans
      (h.lift_return_outside lifted p away)
  have readS : (words w).value = sValue s := by
    have keep := digest_preserved s.mem w.mem (signature s) h.signatureRead.extent 32
      (by change _ ≤ 64; decide) (fun p hit => frame p (fun stk => h.stackSignature p ⟨stk,hit⟩))
    rw [decoded.scalar]
    exact congrArg Crypto.P256.ModAdd.Words.value keep
  have rAt : (readLimbs w.mem (pointSlot s 544 32).base).value = rValue s := by
    rw [savedR, read_written_scalar, r.scalar]
  have enterKeep (reg : GPR) (a8 : reg ≠ .r8) (a9 : reg ≠ .r9) (a10 : reg ≠ .r10)
      (a11 : reg ≠ .r11) (ac : reg ≠ .rcx) : z.regs.get reg = u.regs.get reg :=
    (gate.registers reg ac).trans (decoded.preserved reg a8 a9 a10 a11)
  have zWords : words z = words w := by
    unfold words
    rw [gate.registers .r8 (by decide), gate.registers .r9 (by decide), gate.registers .r10 (by decide),
      gate.registers .r11 (by decide)]
  have done : (words z).value = sValue s := by rw [zWords, readS]
  by_cases zero : sValue s = 0
  · have target : z.rip = s.rip + (if sValue s = 0 ∨ halfOrder < sValue s then 0x453#64 else 0xff#64) := by
      rw [gate.pc, readS, if_pos zero, if_pos (Or.inl zero)]
    refine ⟨z, _, lead.append tested,
      ⟨target, gate.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, done⟩, ?_, SObserved.zero zero decoded.pc decoded.live⟩
    · exact (enterKeep .rsp (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.stack
    · exact (enterKeep .rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.verdict
    · exact (enterKeep .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.output
    · exact (enterKeep .r13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.hash
    · exact (enterKeep .r15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.modulus
    · change ∀ p, ¬ (pointSlot s 544 32).Contains p → (execute sZeroGate w).mem.read p = t.mem.read p
      rw [gate.memory]
      exact writeApart
    · change (readLimbs (execute sZeroGate w).mem (pointSlot s 544 32).base).value = rValue s
      rw [gate.memory]
      exact rAt
    · simp only [sPrefixTrace, List.length_append, parent_trace_length]
      decide
  have next : z.rip = s.rip + 0xd7#64 := by rw [gate.pc, readS, if_neg zero]
  let seen := (past.append lead).append tested
  obtain ⟨pointer, ptrPC, ptrLive, ptr, linkReg, linkMem⟩ :=
    h.half_order_pointer next gate.live (seen.keeps_code root (h.code .verify))
  let v := step halfOrderAddress z
  let q := execute sBoundGate v
  obtain ⟨compared, final⟩ := h.check_s_bound ptrPC ptrLive ptr ((seen.append pointer).keeps_code root (h.code .verify))
  have vWords : words v = words z := by
    unfold words
    rw [linkReg .r8 (by decide), linkReg .r9 (by decide), linkReg .r10 (by decide), linkReg .r11 (by decide)]
  have qWords : words q = words v := by
    unfold words
    rw [final.registers .r8 (by decide), final.registers .r9 (by decide), final.registers .r10 (by decide),
      final.registers .r11 (by decide)]
  have table : (halfOrderWordsAt v).value = halfOrder := by
    let slot := regionSlice (linked s) 0x1978 32
    have fits : 0x1978 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
    have same := read_limbs_of_agreement s.mem w.mem slot (regionSlice_valid _ _ _ h.image.extent fits)
      (by change 32 ≤ 32; decide) (fun p hit => frame p
      (fun stk => h.stackCode p ⟨stk, regionSlice_inside _ _ _ h.image.extent fits p hit⟩))
    have form : halfOrderWordsAt v = readLimbs w.mem slot.base := by
      unfold halfOrderWordsAt readLimbs
      rw [ptr, linkMem, gate.memory]
      rfl
    rw [form, same]
    exact curve.halfOrderValue
  have qMem : q.mem = w.mem := final.memory.trans (linkMem.trans gate.memory)
  have qKeep (r : GPR) (na : r ≠ .rax) (nd : r ≠ .rdx) (a8 : r ≠ .r8) (a9 : r ≠ .r9)
      (a10 : r ≠ .r10) (a11 : r ≠ .r11) (ac : r ≠ .rcx) : q.regs.get r = u.regs.get r :=
    (final.registers r na).trans ((linkReg r nd).trans (enterKeep r a8 a9 a10 a11 ac))
  refine ⟨q, _, ((lead.append tested).append pointer).append compared,
    ⟨?_, final.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, SObserved.nonzero zero decoded.pc decoded.live next gate.live ptrPC ptr ptrLive⟩
  · rw [final.pc, table, vWords, done]
    simp [zero]
  · exact (qKeep .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.stack
  · exact (qKeep .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.verdict
  · exact (qKeep .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.output
  · exact (qKeep .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.hash
  · exact (qKeep .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.modulus
  · simpa only [qMem] using writeApart
  · simpa only [qMem] using rAt
  · rw [qWords, vWords, done]
  · simp only [sPrefixTrace, List.length_append, parent_trace_length]
    decide

theorem Entry.s_gate {s t u : Cpu} {a : Authority} {history : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (family s.rip) a s history u)
    (lifted : LiftReturned s t) (r : RTest s t u) (range : rValue s < order) :
    ∃ v events, LinkedReplay (family s.rip) a u events v ∧ STest s t v ∧ events.length ≤ 28 := by
  obtain ⟨out,events,path,effect,bound,_⟩ := h.s_gate_observed curve past lifted r range
  exact ⟨out,events,path,effect,bound⟩

end Discv5.Imported.Secp256k1Verify.X86_64
