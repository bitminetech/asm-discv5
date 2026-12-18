import ImportedProofs.Secp256k1ECDH.X86_64.Code
import ImportedProofs.Secp256k1PublicKey.Validation
import Proofs.P256PointLoad.X86Compare
import Proofs.KzgFrFromBytes.Compare

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open Secp256k1PublicKey
open Secp256k1PublicKey.X86_64 (decodeChunk)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Crypto.P256.PointLoad.X86_64 (limbs copyInput copy_input)
open Crypto.Keccak256 (byteLength)

/- Adapt the pinned Proofs.P256PointLoad.X86Compare comparison to the
ECDH wrapper's order table in RDX. -/

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

def compareWord (carried : Bool) (reg : GPR) (off : Val) : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg reg), 3⟩,
    ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.mem (fromReg .rdx off)),
      if carried then 4 else 3⟩]

def compareModulus : List Instr :=
  compareWord false .r8 0 ++ compareWord true .r9 8 ++ compareWord true .r10 16 ++ compareWord true .r11 24

theorem comparison_code :
    ((instructions.drop 24).take 8).mapM decodeChunk = some compareModulus ∧
    byteLength (instructions.take 24) = 0x52 := by decide +kernel

def modulusWordsAt (s : Cpu) : Words :=
  let base := s.regs.get .rdx
  ⟨s.mem.readSize .q base, s.mem.readSize .q (base + 8#64), s.mem.readSize .q (base + 16#64),
    s.mem.readSize .q (base + 24#64)⟩

structure WordComparison (carried : Bool) (reg : GPR) (off : Val) (s t : Cpu) : Prop where
  borrow : t.flags.cf = (subWord (s.regs.get reg) (s.mem.readSize .q (s.regs.get .rdx + off))
    (carried && s.flags.cf)).2
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + (if carried then 7 else 6)

theorem word_compare (carried : Bool) (reg : GPR) (off : Val) (s : Cpu) (live : s.ms = none) :
    WordComparison carried reg off s (execute (compareWord carried reg off) s) := by
  have copyLive : (copyInput s reg).ms = none := live
  cases carried <;> simp only [compareWord, Bool.false_eq_true, if_false, if_true,
    execute, List.foldl_cons, List.foldl_nil, copy_input _ _ live]
  · rw [step_sub_operand _ _ _ _ copyLive rfl]
    constructor <;> simp [copyInput, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, sub_borrow,
      live, BitVec.add_assoc]
    intro r away
    simp [Regs.get_set_ne, Ne.symm away]
  · rw [step_sbb_operand _ _ _ _ copyLive rfl]
    constructor <;> simp [copyInput, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, sbb_borrow,
      live, BitVec.add_assoc]
    intro r away
    simp [Regs.get_set_ne, Ne.symm away]

structure Comparison (s t : Cpu) : Prop where
  borrow : t.flags.cf = (subLimbs (limbs s) (modulusWordsAt s)).2
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 27#64
  live : t.ms = none

private def borrowAfter (s : Cpu) (reg : GPR) (off : Val) (incoming : Bool) : Bool :=
  (subWord (s.regs.get reg) (s.mem.readSize .q (s.regs.get .rdx + off)) incoming).2

private theorem borrow_rebase {carried reg off s t} (prior : WordComparison carried reg off s t)
    (next : GPR) (offset : Val) (incoming : Bool) (preserved : next ≠ .rax) :
    borrowAfter t next offset incoming = borrowAfter s next offset incoming := by
  rw [borrowAfter, borrowAfter, prior.saved _ preserved, prior.saved .rdx (by decide), prior.memory]

private theorem compare_borrow (reg : GPR) (off : Val) (s : Cpu) (live : s.ms = none) :
    (execute (compareWord true reg off) s).flags.cf = borrowAfter s reg off s.flags.cf := by
  simpa only [Bool.true_and] using (word_compare true reg off s live).borrow

theorem compare_effect (s : Cpu) (live : s.ms = none) : Comparison s (execute compareModulus s) := by
  simp only [compareModulus, execute_append]
  let a := execute (compareWord false .r8 0) s
  let b := execute (compareWord true .r9 8) a
  let c := execute (compareWord true .r10 16) b
  let t := execute (compareWord true .r11 24) c
  change Comparison s t
  have first := word_compare false .r8 0 s live
  have second := word_compare true .r9 8 a first.live
  have third := word_compare true .r10 16 b second.live
  have fourth := word_compare true .r11 24 c third.live
  have aBorrow : a.flags.cf = borrowAfter s .r8 0 false := first.borrow
  have bBorrow : b.flags.cf = borrowAfter s .r9 8 (borrowAfter s .r8 0 false) := by
    rw [show b.flags.cf = borrowAfter a .r9 8 a.flags.cf from compare_borrow .r9 8 a first.live,
      borrow_rebase first .r9 8 _ (by decide), aBorrow]
  have cBorrow : c.flags.cf = borrowAfter s .r10 16 (borrowAfter s .r9 8 (borrowAfter s .r8 0 false)) := by
    rw [show c.flags.cf = borrowAfter b .r10 16 b.flags.cf from compare_borrow .r10 16 b second.live,
      borrow_rebase second .r10 16 _ (by decide), borrow_rebase first .r10 16 _ (by decide), bBorrow]
  refine ⟨?_, fourth.memory.trans (third.memory.trans (second.memory.trans first.memory)), ?_, ?_, fourth.live⟩
  · rw [show t.flags.cf = borrowAfter c .r11 24 c.flags.cf from compare_borrow .r11 24 c third.live,
      borrow_rebase third .r11 24 _ (by decide), borrow_rebase second .r11 24 _ (by decide),
      borrow_rebase first .r11 24 _ (by decide), cBorrow]
    simp only [borrowAfter, limbs, modulusWordsAt, subLimbs, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · intro r h
    exact (fourth.saved r h).trans ((third.saved r h).trans ((second.saved r h).trans (first.saved r h)))
  · rw [show t.rip = c.rip + 7#64 from fourth.pc, show c.rip = b.rip + 7#64 from third.pc,
      show b.rip = a.rip + 7#64 from second.pc, show a.rip = s.rip + 6#64 from first.pc]
    simp only [BitVec.add_assoc]
    rfl

theorem compare_accept (s : Cpu) (live : s.ms = none) :
    (execute compareModulus s).flags.cf = true ↔ (limbs s).value < (modulusWordsAt s).value := by
  rw [(compare_effect s live).borrow, borrow_limbs]

private def maskReg : Instr := ⟨.bin .sbb .q (.reg .rdx) (.reg .rdx), 3⟩
private def copyLow : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩
private def merge (src : GPR) : Instr := ⟨.bin .or .q (.reg .rcx) (.reg src), 3⟩
private def rejectStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
private def testMask : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rdx), 3⟩
private def reject : Instr := ⟨.jcc .e 0xab, 6⟩

def gateCode : List Instr :=
  [maskReg, copyLow, merge .r9, merge .r10, merge .r11, rejectStatus, testMask, reject]

theorem gate_code :
    ((instructions.drop 32).take 8).mapM decodeChunk = some gateCode ∧
    byteLength (instructions.take 32) = 0x6d := by decide +kernel

private theorem self_mask (a : Val) (borrow : Bool) :
    (subWord a a borrow).1 = (if borrow then BitVec.allOnes 64 else 0#64) := by
  apply BitVec.eq_of_toNat_eq
  cases borrow
  · have h := Crypto.P256.ModAdd.subWord_value a a false
    have bound := (subWord a a false).1.isLt
    change (subWord a a false).1.toNat = 0
    cases b : (subWord a a false).2 <;> rw [b] at h <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Crypto.P256.ModAdd.B, Nat.reducePow] at h <;>
      omega
  · have h := Crypto.P256.ModAdd.subWord_value a a true
    change (subWord a a true).1.toNat = 18446744073709551615
    cases b : (subWord a a true).2 <;> rw [b] at h <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Crypto.P256.ModAdd.B, Nat.reducePow] at h <;>
      omega

private def maskState (s : Cpu) : Cpu :=
  let v := s.regs.get .rdx
  ((s.setFlags (Flags.sbb .q v v s.flags.cf s.flags)).setReg .q .rdx
    (if s.flags.cf then BitVec.allOnes 64 else 0#64)).setRip (s.rip + 3#64)

private theorem mask_step (s : Cpu) (live : s.ms = none) : step maskReg s = maskState s := by
  rw [maskReg, step_sbb_operand _ _ _ _ live rfl]
  simp [maskState, Cpu.readOperand, Cpu.getReg, self_mask]

private def copied (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rcx (s.regs.get .r8), rip := s.rip + 3#64 }

private theorem copy_step (s : Cpu) (live : s.ms = none) : step copyLow s = copied s := by
  simp [copyLow, copied, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private def merged (s : Cpu) (src : GPR) : Cpu :=
  let v := s.regs.get .rcx ||| s.regs.get src
  let t := { s with regs := s.regs.set .rcx v, rip := s.rip + 3#64 }
  { t with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 } }

private theorem merge_step (s : Cpu) (src : GPR) (live : s.ms = none) :
    step (merge src) s = merged s src := by
  rw [merge, step_or_reg_op .q .rcx false (.reg src) live rfl]
  simp [merged, Cpu.readOperand, Cpu.getReg, Value.writeView_q, Value.trunc_q]

private def marked (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rax 4#64, rip := s.rip + 5#64 }

private theorem status_step (s : Cpu) (live : s.ms = none) :
    step rejectStatus s = marked s := by
  simp [rejectStatus, marked, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc, show Size.d.mask = 0xffffffff#64 from rfl]

private def scanCode : List Instr :=
  [maskReg, copyLow, merge .r9, merge .r10, merge .r11, rejectStatus, testMask]

private def markTest (s : Cpu) : Cpu :=
  { s with
    rip := s.rip + 3#64
    flags := Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rdx)
      (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 } }

private theorem test_step (s : Cpu) (live : s.ms = none) : step testMask s = markTest s := by
  rw [testMask, step_test_reg_reg .q .rcx .rdx live]
  simp [markTest, Value.trunc_q, Cpu.getReg]

private def scanned (s : Cpu) : Cpu :=
  markTest (marked (merged (merged (merged (copied (maskState s)) .r9) .r10) .r11))

private theorem scan_symbolic (s : Cpu) (live : s.ms = none) :
    execute scanCode s = scanned s := by
  simp only [scanned, scanCode, execute, List.foldl_cons, List.foldl_nil,
    mask_step _ live, copy_step _ (show (maskState s).ms = none from live),
    show ∀ q r, (merged q r).ms = q.ms from fun _ _ => rfl,
    show ∀ q, (copied q).ms = q.ms from fun _ => rfl,
    show ∀ q, (maskState q).ms = q.ms from fun _ => rfl,
    show ∀ q, (marked q).ms = q.ms from fun _ => rfl,
    merge_step, status_step, test_step, live]

private theorem scan_pc (s : Cpu) : (scanned s).rip = s.rip + 23#64 := by
  simp only [scanned, markTest, marked, merged, copied, maskState, Cpu.setRip,
    BitVec.add_assoc, BitVec.reduceAdd]

private theorem words_or_zero (a b c d : Val) :
    (((a ||| b) ||| c) ||| d) = 0#64 ↔ (⟨a, b, c, d⟩ : Words).value = 0 := by
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
  simp only [← BitVec.toNat_inj, Words.value, Crypto.P256.ModAdd.B, Nat.reducePow]
  change ((a.toNat = 0 ∧ b.toNat = 0) ∧ c.toNat = 0) ∧ d.toNat = 0 ↔
    a.toNat + 2^64 * b.toNat + 2^128 * c.toNat + 2^192 * d.toNat = 0
  omega

private theorem scan_flags (s : Cpu) :
    (scanned s).flags.zf = true ↔ ¬ (s.flags.cf = true ∧ (limbs s).value ≠ 0) := by
  have zero := words_or_zero (s.regs.get .r8) (s.regs.get .r9) (s.regs.get .r10) (s.regs.get .r11)
  cases c : s.flags.cf <;> simp (config := {decide := true}) [scanned, markTest, marked, merged,
    copied, maskState, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView_q, Value.trunc_q,
    Flags.logic, Flags.fromResult, Value.isZero, Regs.get_set_same, Regs.get_set_ne, c, limbs]
  rw [show (18446744073709551615#64 : Val) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  exact zero

private theorem reject_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 177#64) = true) :
    step reject s = s.setRip (s.rip + if s.flags.zf then 177#64 else 6#64) := by
  unfold reject
  rw [step_jcc _ _ live (fun _ => by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target)]
  cases flags : s.flags.zf <;> simp [Cc.eval, flags, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]

theorem gate_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 200#64) = true) :
    let t := execute gateCode s
    t.rip = s.rip + (if s.flags.cf = true ∧ (limbs s).value ≠ 0 then 29#64 else 200#64) ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ limbs t = limbs s ∧
    t.regs.get .rax = 4#64 ∧ t.ms = none := by
  have code : gateCode = scanCode ++ [reject] := rfl
  have exactTarget : canonical ((scanned s).rip + 177#64) = true := by
    simpa only [scan_pc, BitVec.add_assoc, BitVec.reduceAdd] using target
  rw [code, execute_append, scan_symbolic s live]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [reject_effect _ (show (scanned s).ms = none from live) exactTarget]
  refine ⟨?_, rfl, ?_, ?_, ?_, live⟩
  · change (scanned s).rip + _ = _
    rw [scan_pc]
    by_cases valid : s.flags.cf = true ∧ (limbs s).value ≠ 0
    · rw [if_pos valid, if_neg (fun h => (scan_flags s).mp h valid)]
      bv_omega
    · rw [if_neg valid, if_pos ((scan_flags s).mpr valid)]
      bv_omega
  all_goals simp (config := {decide := true}) [scanned, markTest, marked, merged, copied,
    maskState, Cpu.setRip, Cpu.setReg, Cpu.setFlags, limbs, Regs.get_set_same, Regs.get_set_ne]

set_option linter.unusedSimpArgs false in
theorem validation_output (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 227#64) = true) :
    (execute (compareModulus ++ gateCode) s).regs.get .r12 = s.regs.get .r12 := by
  rw [execute_append]
  let c := execute compareModulus s
  have compared := compare_effect s live
  have address : canonical ((scanned c).rip + 177#64) = true := by
    rw [scan_pc, show c.rip = _ from compared.pc]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target
  change (execute gateCode c).regs.get .r12 = _
  rw [show gateCode = scanCode ++ [reject] from rfl, execute_append, scan_symbolic c compared.live]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [reject_effect _ (show (scanned c).ms = none from compared.live) address]
  simp (config := {decide := true}) [scanned, markTest, marked, merged, copied, maskState,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.get_set_ne]
  exact compared.saved .r12 (by decide)

theorem validation_effect (s : Cpu) (live : s.ms = none) (constants : (modulusWordsAt s).value = order)
    (target : canonical (s.rip + 227#64) = true) :
    let t := execute (compareModulus ++ gateCode) s
    t.rip = s.rip + (if validScalar (limbs s).value then 56#64 else 227#64) ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ limbs t = limbs s ∧
    t.regs.get .rax = 4#64 ∧ t.ms = none := by
  rw [execute_append]
  let c := execute compareModulus s
  have compared := compare_effect s live
  have branchTarget : canonical (c.rip + 200#64) = true := by
    rw [show c.rip = _ from compared.pc, BitVec.add_assoc]
    exact target
  have keeps : limbs c = limbs s := by
    simp only [c, limbs, compared.saved _ (by decide : GPR.r8 ≠ .rax),
      compared.saved _ (by decide : GPR.r9 ≠ .rax), compared.saved _ (by decide : GPR.r10 ≠ .rax),
      compared.saved _ (by decide : GPR.r11 ≠ .rax)]
  obtain ⟨pc, mem, sp, words, code, running⟩ := gate_effect c compared.live branchTarget
  refine ⟨?_, mem.trans compared.memory, sp.trans (compared.saved .rsp (by decide)), words.trans keeps,
    code, running⟩
  have valid : (c.flags.cf = true ∧ (limbs c).value ≠ 0) ↔ validScalar (limbs s).value := by
    rw [compare_accept s live, constants, keeps, validScalar]
    omega
  rw [pc, compared.pc]
  by_cases accepts : validScalar (limbs s).value
  · rw [if_pos accepts, if_pos (valid.mpr accepts)]
    bv_omega
  · rw [if_neg accepts, if_neg (fun h => accepts (valid.mp h))]
    bv_omega

open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

set_option linter.unusedSimpArgs false in
private theorem compare_word_public (carried : Bool) (reg : GPR) (off : Val)
    {s t : Cpu} (pc : s.rip = t.rip) (pool : s.regs.get .rdx = t.regs.get .rdx)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (compareWord carried reg off) s = publicEvents (compareWord carried reg off) t := by
  cases carried <;>
    simp (config := {decide := true}) [compareWord, publicEvents, copy_input _ _ ls, copy_input _ _ lt,
      copyInput, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Regs.get_set_ne, fromReg, Ea.addr, Ea.offset, pc, pool]

private def compareAndGate : List (Bool × GPR × Val) → List Instr
  | [] => gateCode
  | (carried, reg, off) :: tail => compareWord carried reg off ++ compareAndGate tail

set_option linter.unusedSimpArgs false in
private theorem gate_trace {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents gateCode s = publicEvents gateCode t := by
  simp only [gateCode, publicEvents]
  rw [mask_step s ls, mask_step t lt]
  rw [copy_step (maskState s) (by exact ls), copy_step (maskState t) (by exact lt)]
  let a := copied (maskState s)
  let b := copied (maskState t)
  rw [merge_step a .r9 (by exact ls), merge_step b .r9 (by exact lt)]
  rw [merge_step (merged a .r9) .r10 (by exact ls), merge_step (merged b .r9) .r10 (by exact lt)]
  rw [merge_step (merged (merged a .r9) .r10) .r11 (by exact ls),
    merge_step (merged (merged b .r9) .r10) .r11 (by exact lt)]
  let c := merged (merged (merged a .r9) .r10) .r11
  let d := merged (merged (merged b .r9) .r10) .r11
  rw [status_step c (by exact ls), status_step d (by exact lt)]
  rw [test_step (marked c) (by exact ls), test_step (marked d) (by exact lt)]
  simp [maskReg, copyLow, merge, rejectStatus, testMask, reject, maskState, copied, merged, marked, markTest,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Cpu.setRip, Cpu.setReg, Cpu.setFlags, a, b, c, d, pc]

private theorem compare_gate_trace (ops : List (Bool × GPR × Val)) {s t : Cpu} (pc : s.rip = t.rip)
    (pool : s.regs.get .rdx = t.regs.get .rdx) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (compareAndGate ops) s = publicEvents (compareAndGate ops) t := by
  induction ops generalizing s t with
  | nil => exact gate_trace pc ls lt
  | cons head tail ih =>
    rcases head with ⟨carried, reg, off⟩
    rw [compareAndGate, publicEvents_append, publicEvents_append, compare_word_public carried reg off pc pool ls lt]
    have a := word_compare carried reg off s ls
    have b := word_compare carried reg off t lt
    rw [ih (a.pc.trans ((congrArg (· + (if carried then 7 else 6)) pc).trans b.pc.symm))
      ((a.saved .rdx (by decide)).trans (pool.trans (b.saved .rdx (by decide)).symm)) a.live b.live]

theorem validation_public {s t : Cpu} (pc : s.rip = t.rip) (pool : s.regs.get .rdx = t.regs.get .rdx)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (compareModulus ++ gateCode) s = publicEvents (compareModulus ++ gateCode) t := by
  exact compare_gate_trace [(false, .r8, 0), (true, .r9, 8), (true, .r10, 16), (true, .r11, 24)] pc pool ls lt


theorem gate_has_no_data (s : Cpu) (a : Crypto.Baseline.Authority) :
    Crypto.Poly1305.X86_64.DataGrants a gateCode s := by
  repeat' first
    | apply And.intro
    | exact ⟨[], rfl, by simp⟩
    | exact trivial

end Discv5.Imported.Secp256k1ECDH.X86_64
