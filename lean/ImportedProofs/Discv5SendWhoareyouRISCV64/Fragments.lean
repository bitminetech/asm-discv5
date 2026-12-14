import ImportedProofs.Discv5SendWhoareyouRISCV64.CallerCalls
import ImportedProofs.Discv5SendWhoareyouRISCV64.CallerSchedule
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame
import ImportedProofs.Discv5ReseedRISCV64.Wrapper
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64
open Crypto.AES128CTR.RISCV64 (decodeChunk)

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

inductive Fragment
  | header | mask | iv | masked | send | leave

def Fragment.first : Fragment → Nat
  | .header => 0
  | .mask => 35
  | .iv => 40
  | .masked => 53
  | .send => 56
  | .leave => 59

def Fragment.count : Fragment → Nat
  | .header => 34
  | .mask => 4
  | .iv => 12
  | .masked => 2
  | .send => 2
  | .leave => 15

private def scalar (kind : Op) (size : Nat) : Crypto.AES128CTR.RISCV64.Op :=
  .core (.core (.core (.scalar ⟨kind, size⟩)))

private def addi (dst src : Reg) (value : Addr) (size : Nat) := scalar (.addi dst src value) size
private def mv (dst src : Reg) := scalar (.add dst 0 src) 2
private def add (dst lhs rhs : Reg) := scalar (.add dst lhs rhs) 4
private def sd (src base : Reg) (offset : Addr) (size : Nat) := scalar (.store .double src base offset) size
private def ld (dst base : Reg) (offset : Addr) (size : Nat) := scalar (.load .double dst base offset) size

def Fragment.code : Fragment → List Crypto.AES128CTR.RISCV64.Op
  | .header =>
    [addi 2 2 (-112#64) 2, sd 1 2 0 2, sd 8 2 8 2, sd 9 2 16 2, sd 18 2 24 2, sd 19 2 32 2, sd 20 2 40 2, sd 21 2 48 2, sd 22 2 56 2, sd 23 2 64 2, sd 24 2 72 2, sd 25 2 80 2, sd 26 2 88 2, sd 27 2 96 2,
      mv 26 10, mv 9 11, addi 17 0 12288 2, addi 17 17 (-1272#64) 4,
      add 18 26 17, addi 19 18 80 4, addi 5 0 47 4,
      sd 5 18 16 4, addi 17 0 72 4, sd 17 18 0 4, addi 17 0 24 2, sd 17 18 8 4,
      sd 0 19 16 4, addi 17 0 72 4, sd 17 19 0 4, addi 17 0 24 2, sd 17 19 8 4,
      addi 10 18 24 4, addi 11 9 88 4, addi 12 0 47 4]
  | .mask => [mv 10 9, addi 11 9 72 4, mv 12 18, mv 13 19]
  | .iv =>
    [addi 17 0 8192 2, addi 17 17 (-1416#64) 4, add 20 26 17, addi 5 0 63 4,
      sd 5 20 16 4, addi 17 0 1304 4, sd 17 20 0 4, addi 17 0 24 2, sd 17 20 8 4,
      addi 10 20 24 4, addi 11 9 72 4, addi 12 0 16 2]
  | .masked => [addi 11 19 24 4, addi 12 0 47 4]
  | .send => [mv 10 26, addi 11 9 32 4]
  | .leave => [ld 1 2 0 2, ld 8 2 8 2, ld 9 2 16 2, ld 18 2 24 2, ld 19 2 32 2, ld 20 2 40 2, ld 21 2 48 2, ld 22 2 56 2, ld 23 2 64 2, ld 24 2 72 2, ld 25 2 80 2, ld 26 2 88 2, ld 27 2 96 2, addi 2 2 112 2, scalar .ret 2]

theorem Fragment.decoded (fragment : Fragment) (binary : Binary) :
    ((binary.chunks.drop fragment.first).take fragment.count).map decodeChunk = fragment.code.map some := by
  cases fragment <;> cases binary <;> rfl

def Fragment.sites : Fragment → List Nat
  | .header => [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 38, 42, 46, 50, 54, 58, 62, 64, 68, 72, 76, 80, 82, 86, 90, 94]
  | .mask => [102, 104, 108, 110]
  | .iv => [116, 118, 122, 126, 130, 134, 138, 142, 144, 148, 152, 156]
  | .masked => [162, 166]
  | .send => [174, 176]
  | .leave => [184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212]

def Fragment.plan (fragment : Fragment) : List (Nat × Crypto.AES128CTR.RISCV64.Op) :=
  fragment.sites.zip fragment.code

set_option maxHeartbeats 45000000 in
theorem Fragment.sites_decoded (fragment : Fragment) (binary : Binary)
    (entry : Nat × Crypto.AES128CTR.RISCV64.Op) (member : entry ∈ fragment.plan) :
    binary.decode entry.1 = some entry.2 := by
  have checked : fragment.plan.all (fun e => binary.decode e.1 == some e.2) = true := by
    cases binary <;> cases fragment <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp checked entry member)

def Fragment.run (fragment : Fragment) (s : CPU) : CPU :=
  fragment.code.foldl (fun cpu op => op.step cpu) s

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64

private theorem movement (s : CPU) (delta : Nat) : (s.advance delta).pc = s.pc + BitVec.ofNat 64 delta := rfl

private theorem store_reg (s : CPU) (src base r : Reg) (addr : Addr) (size : Nat) :
    ((sd src base addr size).step s).reg r = s.reg r := by
  simp [sd, scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.store]

private theorem store_pc (s : CPU) (src base : Reg) (addr : Addr) (size : Nat) :
    ((sd src base addr size).step s).pc = s.pc + BitVec.ofNat 64 size := by
  simp [sd, scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.store]

private theorem add_pc (s : CPU) (dst lhs rhs : Reg) (size : Nat) :
    ((scalar (.add dst lhs rhs) size).step s).pc = s.pc + BitVec.ofNat 64 size := by
  simp [scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]

private theorem add_reg (s : CPU) (dst lhs rhs r : Reg) (size : Nat) :
    ((scalar (.add dst lhs rhs) size).step s).reg r =
      (if r = 0 then 0 else if r = dst then s.reg lhs + s.reg rhs else s.reg r) := by
  simp [scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, reg_put]

private theorem addi_pc (s : CPU) (dst src : Reg) (delta : Addr) (size : Nat) :
    ((addi dst src delta size).step s).pc = s.pc + BitVec.ofNat 64 size := by
  simp [addi, scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]

private theorem addi_reg (s : CPU) (dst src r : Reg) (delta : Addr) (size : Nat) :
    ((addi dst src delta size).step s).reg r =
      (if r = 0 then 0 else if r = dst then s.reg src + delta else s.reg r) := by
  simp [addi, scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, reg_put]

private def runOps (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) : CPU :=
  ops.foldl (fun cpu op => op.step cpu) s

private def headerStack := Fragment.header.code.take 14
private def headerBody := Fragment.header.code.drop 14

set_option linter.unusedSimpArgs false in
private theorem stack_arguments (s : CPU) :
    let out := runOps headerStack s
    out.pc = s.pc + 28#64 ∧ out.reg 2#5 = s.reg 2#5 - 112#64 ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 11#5 := by
  simp (config := {decide := true}) [runOps, headerStack, Fragment.code, store_reg, store_pc,
    addi_reg, addi_pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]

set_option linter.unusedSimpArgs false in
private theorem body_arguments (s : CPU) :
    let out := runOps headerBody s
    let tmp := s.reg 10#5 + 11016#64
    out.pc = s.pc + 70#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 26#5 = s.reg 10#5 ∧ out.reg 9#5 = s.reg 11#5 ∧
      out.reg 18#5 = tmp ∧ out.reg 19#5 = tmp + 80#64 ∧
      out.reg 10#5 = tmp + 24#64 ∧ out.reg 11#5 = s.reg 11#5 + 88#64 ∧
      out.reg 12#5 = 47#64 := by
  simp (config := {decide := true}) [runOps, headerBody, Fragment.code, mv, add,
    store_reg, store_pc, add_reg, add_pc, addi_reg, addi_pc, BitVec.add_assoc]
  exact reg_zero s

theorem header_arguments (s : CPU) :
    let out := Fragment.header.run s
    let tmp := s.reg 10#5 + 11016#64
    out.pc = s.pc + 98#64 ∧ out.reg 2#5 = s.reg 2#5 - 112#64 ∧
      out.reg 26#5 = s.reg 10#5 ∧ out.reg 9#5 = s.reg 11#5 ∧
      out.reg 18#5 = tmp ∧ out.reg 19#5 = tmp + 80#64 ∧
      out.reg 10#5 = tmp + 24#64 ∧ out.reg 11#5 = s.reg 11#5 + 88#64 ∧
      out.reg 12#5 = 47#64 := by
  have ⟨stackPC, stackSP, stackA0, stackA1⟩ := stack_arguments s
  have body := body_arguments (runOps headerStack s)
  have out : Fragment.header.run s = runOps headerBody (runOps headerStack s) := by
    unfold Fragment.run runOps headerBody headerStack
    rw [← List.foldl_append, List.take_append_drop]
  rw [stackPC, stackSP, stackA0, stackA1, BitVec.add_assoc] at body
  rw [out]
  exact body

set_option linter.unusedSimpArgs false in
theorem mask_arguments (s : CPU) :
    let out := Fragment.mask.run s
    out.pc = s.pc + 10#64 ∧ out.reg 10#5 = s.reg 9#5 ∧ out.reg 11#5 = s.reg 9#5 + 72#64 ∧
      out.reg 12#5 = s.reg 18#5 ∧ out.reg 13#5 = s.reg 19#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [Fragment.run, Fragment.code, addi, mv, scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    movement, BitVec.add_assoc]
  exact reg_zero s

set_option linter.unusedSimpArgs false in
theorem iv_arguments (s : CPU) :
    let out := Fragment.iv.run s
    let packet := s.reg 26#5 + 6776#64
    out.pc = s.pc + 42#64 ∧ out.reg 20#5 = packet ∧ out.reg 10#5 = packet + 24#64 ∧
      out.reg 11#5 = s.reg 9#5 + 72#64 ∧ out.reg 12#5 = 16#64 := by
  simp (config := {decide := true}) [Fragment.run, Fragment.code, add,
    store_reg, store_pc, add_reg, add_pc, addi_reg, addi_pc, BitVec.add_assoc]
  exact reg_zero s

set_option linter.unusedSimpArgs false in
theorem masked_arguments (s : CPU) :
    let out := Fragment.masked.run s
    out.pc = s.pc + 8#64 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 19#5 + 24#64 ∧
      out.reg 12#5 = 47#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [Fragment.run, Fragment.code, addi, scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    movement, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem send_arguments (s : CPU) :
    let out := Fragment.send.run s
    out.pc = s.pc + 6#64 ∧ out.reg 10#5 = s.reg 26#5 ∧ out.reg 11#5 = s.reg 9#5 + 32#64 ∧
      out.mem = s.mem := by
  simp (config := {decide := true}) [Fragment.run, Fragment.code, addi, mv, scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    movement, BitVec.add_assoc]
  exact reg_zero s

private theorem keep_addi (s : CPU) (dst src r : Reg) (value : Addr) (size : Nat)
    (notTarget : r ≠ dst) : ((addi dst src value size).step s).reg r = s.reg r := by
  rw [addi_reg]
  simp only [if_neg notTarget]
  by_cases zero : r = 0
  · subst r
    exact (if_pos rfl).trans (reg_zero s).symm
  · rw [if_neg zero]

private theorem keep_add (s : CPU) (dst a b r : Reg) (size : Nat)
    (notTarget : r ≠ dst) : ((scalar (.add dst a b) size).step s).reg r = s.reg r := by
  rw [add_reg]
  simp only [if_neg notTarget]
  by_cases zero : r = 0
  · subst r
    exact (if_pos rfl).trans (reg_zero s).symm
  · rw [if_neg zero]

theorem mask_keeps {s : CPU} {r : Reg}
    (a0 : r ≠ 10) (a1 : r ≠ 11) (a2 : r ≠ 12) (a3 : r ≠ 13) :
    (Fragment.mask.run s).reg r = s.reg r := by
  simp only [Fragment.run, Fragment.code, mv, List.foldl_cons, List.foldl_nil]
  rw [keep_add _ _ _ _ _ _ a3, keep_add _ _ _ _ _ _ a2,
    keep_addi _ _ _ _ _ _ a1, keep_add _ _ _ _ _ _ a0]

set_option linter.unusedSimpArgs false in
theorem iv_keeps {s : CPU} {r : Reg}
    (a0 : r ≠ 10) (a1 : r ≠ 11) (a2 : r ≠ 12)
    (a7 : r ≠ 17) (t0 : r ≠ 5) (s4 : r ≠ 20) :
    (Fragment.iv.run s).reg r = s.reg r := by
  by_cases zero : r = 0
  · subst r
    rw [reg_zero, reg_zero]
  · have false0 : r ≠ 0#5 := zero
    simp only [Fragment.run, Fragment.code, List.foldl_cons, List.foldl_nil, add,
      add_reg, addi_reg, store_reg, if_neg zero, if_neg false0, if_neg a0, if_neg a1,
      if_neg a2, if_neg a7, if_neg t0, if_neg s4]

theorem masked_keeps {s : CPU} {r : Reg} (a1 : r ≠ 11) (a2 : r ≠ 12) :
    (Fragment.masked.run s).reg r = s.reg r := by
  simp only [Fragment.run, Fragment.code, List.foldl_cons, List.foldl_nil]
  rw [keep_addi _ _ _ _ _ _ a2, keep_addi _ _ _ _ _ _ a1]

theorem send_keeps {s : CPU} {r : Reg} (a0 : r ≠ 10) (a1 : r ≠ 11) :
    (Fragment.send.run s).reg r = s.reg r := by
  simp only [Fragment.run, Fragment.code, mv, List.foldl_cons, List.foldl_nil]
  rw [keep_addi _ _ _ _ _ _ a1, keep_add _ _ _ _ _ _ a0]

private abbrev LocalOp := Crypto.AES128CTR.RISCV64.Op

private def linear : LocalOp → Bool
  | .core (.core (.core (.scalar ⟨op, _⟩))) =>
    match op with
    | .addi .. | .add .. | .store .. | .load .. => true
    | _ => false
  | _ => false

set_option linter.unusedSimpArgs false in
private theorem linear_pc (op : LocalOp) (live : linear op = true) (s : CPU) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op <;> try (simp [linear] at live)
  case core inner =>
    cases inner <;> try (simp [linear] at live)
    case core inner =>
      cases inner <;> try (simp [linear] at live)
      case core inner =>
        cases inner <;> try (simp [linear] at live)
        case scalar ins =>
          obtain ⟨op, size⟩ := ins
          cases op <;> simp_all [linear, Crypto.AES128CTR.RISCV64.Op.step,
              Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
              Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.AES128CTR.RISCV64.Op.width,
              Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.width,
              Crypto.HMACSHA256.RISCV64.Op.width]

private def adjacent : List (Nat × LocalOp) → Bool
  | p :: q :: tail =>
    (linear p.2 && (p.1 + p.2.width == q.1)) && adjacent (q :: tail)
  | _ => true

private def observed : List (Nat × LocalOp) → CPU → List (List Access)
  | [], _ => []
  | p :: rest, s => p.2.accesses s :: observed rest (p.2.step s)

def Fragment.events (fragment : Fragment) (s : CPU) : List (List Access) :=
  observed fragment.plan s

private def operands : List LocalOp → CPU → List Access
  | [], _ => []
  | op :: rest, s => (op.accesses s).tail ++ operands rest (op.step s)

private theorem observed_operands (ops : List (Nat × LocalOp)) (s : CPU) :
    (observed ops s).flatMap List.tail = operands (ops.map Prod.snd) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons head rest ih => simp [observed, operands, ih]

def Fragment.data (fragment : Fragment) (s : CPU) : List Access :=
  (fragment.events s).flatMap List.tail

private theorem Fragment.data_ops (fragment : Fragment) (s : CPU) :
    fragment.data s = operands fragment.code s := by
  rw [Fragment.data, Fragment.events, observed_operands]
  have code : fragment.plan.map Prod.snd = fragment.code := by cases fragment <;> rfl
  rw [code]

private theorem load_reg (s : CPU) (dst base r : Reg) (addr : Addr) (size : Nat) :
    ((ld dst base addr size).step s).reg r =
      (if r = 0 then 0 else if r = dst then s.mem.read64 (s.reg base + addr) else s.reg r) := by
  simp [ld, scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.load, reg_put]



private theorem store_mem (s : CPU) (src base : Reg) (offset : Addr) (size : Nat) :
    ((sd src base offset size).step s).mem =
      s.mem.write64 (s.reg base + offset) (s.reg src) := rfl

private theorem add_mem (s : CPU) (dst lhs rhs : Reg) (size : Nat) :
    ((scalar (.add dst lhs rhs) size).step s).mem = s.mem := rfl

private theorem addi_mem (s : CPU) (dst src : Reg) (offset : Addr) (size : Nat) :
    ((addi dst src offset size).step s).mem = s.mem := rfl

private theorem lw_mem (s : CPU) (dst base : Reg) (offset : Addr) (size : Nat) :
    ((ld dst base offset size).step s).mem = s.mem := rfl

open Discv5.Reseed.RISCV64 (saveLocations wordFold wordsInstr saveWordSequence)

def savedMemory (s : CPU) : Arm64.Memory :=
  saveLocations.foldl (wordFold (s.reg 2#5 - 112#64) s.reg) s.mem

private theorem runOps_cons (i : Crypto.AES128CTR.RISCV64.Op)
    (tail : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    runOps (i :: tail) s = runOps tail (i.step s) := rfl

private theorem header_stack_bytes (s : CPU) :
    (runOps headerStack s).mem = savedMemory s := by
  let scalarOp := fun (i : Instruction) =>
    (Crypto.AES128CTR.RISCV64.Op.core (.core (.core (.scalar i))))
  have instructions : headerStack =
      addi 2 2 (-112#64) 2 :: (saveLocations.map wordsInstr).map scalarOp := by
    rfl
  have sequence (ops : List Instruction) (t : CPU) :
      runOps (ops.map scalarOp) t = Crypto.RISCV64.run ops t := by
    induction ops generalizing t with
    | nil => rfl
    | cons i tail ih => exact ih (i.step t)
  rw [instructions, runOps_cons, sequence]
  let shifted := (addi 2 2 (-112#64) 2).step s
  have saved := congrArg CPU.mem (saveWordSequence shifted saveLocations)
  rw [saved]
  have sp : shifted.reg 2#5 = s.reg 2#5 - 112#64 := by
    simp [shifted, addi_reg, BitVec.sub_eq_add_neg]
  have unchanged (loc : Reg × Nat) (h : loc ∈ saveLocations) : shifted.reg loc.1 = s.reg loc.1 := by
    have neq : loc.1 ≠ 2#5 := by
      simp only [saveLocations, Discv5.Reseed.RISCV64.savedRegisters,
        List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' rcases h with rfl | h
      all_goals decide +kernel
    simp only [shifted, addi_reg]
    split
    · rename_i zero
      rw [zero]
      exact (reg_zero s).symm
    · exact if_neg (show loc.1 ≠ (2 : Reg) from neq)
  have same (xs : List (Reg × Nat)) (known : ∀ loc ∈ xs, loc ∈ saveLocations) (m : Arm64.Memory) :
      xs.foldl (wordFold (s.reg 2#5 - 112#64) shifted.reg) m =
        xs.foldl (wordFold (s.reg 2#5 - 112#64) s.reg) m := by
    induction xs generalizing m with
    | nil => rfl
    | cons loc tail ih =>
      simp only [List.foldl_cons, wordFold, unchanged _ (known _ List.mem_cons_self)]
      exact ih (fun q h => known q (List.mem_cons_of_mem _ h)) _
  change saveLocations.foldl (wordFold (shifted.reg 2#5) shifted.reg) s.mem = _
  rw [sp]
  exact same _ (fun _ h => h) _

set_option linter.unusedSimpArgs false in
private theorem header_body_bytes (s : CPU) :
    let work := s.reg 10#5 + 11016#64
    (runOps headerBody s).mem =
      (((((s.mem.write64 (work + 16#64) 47#64).write64 work 72#64).write64
        (work + 8#64) 24#64).write64 (work + 96#64) 0).write64
        (work + 80#64) 72#64).write64 (work + 88#64) 24#64 := by
  simp (config := {decide := true}) [runOps, headerBody, Fragment.code, mv, add,
    store_mem, add_mem, addi_mem, store_reg, addi_reg, add_reg, reg_zero, BitVec.add_assoc]
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp only [zero, BitVec.zero_add]

theorem header_bytes (s : CPU) :
    let work := s.reg 10#5 + 11016#64
    (Fragment.header.run s).mem =
      ((((((savedMemory s).write64 (work + 16#64) 47#64).write64 work 72#64).write64
        (work + 8#64) 24#64).write64 (work + 96#64) 0).write64
        (work + 80#64) 72#64).write64 (work + 88#64) 24#64 := by
  have memory := header_body_bytes (runOps headerStack s)
  rw [header_stack_bytes, (stack_arguments s).2.2.1] at memory
  have out : Fragment.header.run s = runOps headerBody (runOps headerStack s) := by
    unfold Fragment.run runOps headerBody headerStack
    rw [← List.foldl_append, List.take_append_drop]
  rw [out]
  exact memory

set_option linter.unusedSimpArgs false in
theorem iv_bytes (s : CPU) :
    let packet := s.reg 26#5 + 6776#64
    (Fragment.iv.run s).mem =
      (((s.mem.write64 (packet + 16#64) 63#64).write64 packet 1304#64).write64
        (packet + 8#64) 24#64) := by
  simp (config := {decide := true}) [Fragment.run, Fragment.code, add,
    store_mem, add_mem, addi_mem, store_reg, add_reg, addi_reg, reg_zero, BitVec.add_assoc]
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp only [zero, BitVec.zero_add]

private theorem sd_operands (s : CPU) (src base : Reg) (off : Addr) (n : Nat) :
    ((sd src base off n).accesses s).tail = [.write (s.reg base + off) .double] := rfl

private theorem ld_operands (s : CPU) (dst base : Reg) (off : Addr) (n : Nat) :
    ((ld dst base off n).accesses s).tail = [.read (s.reg base + off) .double] := rfl

private theorem add_operands (s : CPU) (dst lhs rhs : Reg) (n : Nat) :
    ((scalar (.add dst lhs rhs) n).accesses s).tail = [] := rfl

private theorem addi_operands (s : CPU) (dst src : Reg) (x : Addr) (n : Nat) :
    ((addi dst src x n).accesses s).tail = [] := rfl

private theorem ret_operands (s : CPU) : ((scalar .ret 2).accesses s).tail = [] := rfl

set_option linter.unusedSimpArgs false in
theorem header_data (s : CPU) :
    Fragment.header.data s =
      let stack := s.reg 2#5 - 112#64
      let ctx := s.reg 10#5
      [.write (stack + 0#64) .double,
        .write (stack + 8#64) .double,
        .write (stack + 16#64) .double,
        .write (stack + 24#64) .double,
        .write (stack + 32#64) .double,
        .write (stack + 40#64) .double,
        .write (stack + 48#64) .double,
        .write (stack + 56#64) .double,
        .write (stack + 64#64) .double,
        .write (stack + 72#64) .double,
        .write (stack + 80#64) .double,
        .write (stack + 88#64) .double,
        .write (stack + 96#64) .double,
        .write (ctx + 11032#64) .double, .write (ctx + 11016#64) .double,
        .write (ctx + 11024#64) .double, .write (ctx + 11112#64) .double,
        .write (ctx + 11096#64) .double, .write (ctx + 11104#64) .double] := by
  rw [Fragment.data_ops]
  simp (config := {decide := true}) [operands, Fragment.code, add, mv,
    sd_operands, add_operands, addi_operands, store_reg, add_reg, addi_reg, reg_zero,
    BitVec.add_assoc, BitVec.sub_eq_add_neg]

set_option linter.unusedSimpArgs false in
theorem iv_data (s : CPU) :
    Fragment.iv.data s =
      [.write (s.reg 26#5 + 6792#64) .double, .write (s.reg 26#5 + 6776#64) .double,
       .write (s.reg 26#5 + 6784#64) .double] := by
  rw [Fragment.data_ops]
  simp (config := {decide := true}) [operands, Fragment.code, add,
    sd_operands, add_operands, addi_operands, store_reg, add_reg, addi_reg, reg_zero,
    BitVec.add_assoc]
  exact reg_zero s

theorem register_operands (s : CPU) :
    Fragment.mask.data s = [] ∧ Fragment.masked.data s = [] ∧ Fragment.send.data s = [] :=
  ⟨rfl, rfl, rfl⟩

theorem mask_data (s : CPU) : Fragment.mask.data s = [] := by
  rw [Fragment.data_ops]
  simp [operands, Fragment.code, mv, add_operands, addi_operands]

theorem masked_data (s : CPU) : Fragment.masked.data s = [] := by
  rw [Fragment.data_ops]
  simp [operands, Fragment.code, addi_operands]

theorem send_data (s : CPU) : Fragment.send.data s = [] := by
  rw [Fragment.data_ops]
  simp [operands, Fragment.code, mv, add_operands, addi_operands]

set_option linter.unusedSimpArgs false in
theorem leave_data (s : CPU) :
    Fragment.leave.data s =
      let stack := s.reg 2#5
      [.read (stack + 0#64) .double,
        .read (stack + 8#64) .double,
        .read (stack + 16#64) .double,
        .read (stack + 24#64) .double,
        .read (stack + 32#64) .double,
        .read (stack + 40#64) .double,
        .read (stack + 48#64) .double,
        .read (stack + 56#64) .double,
        .read (stack + 64#64) .double,
        .read (stack + 72#64) .double,
        .read (stack + 80#64) .double,
        .read (stack + 88#64) .double,
        .read (stack + 96#64) .double] := by
  rw [Fragment.data_ops]
  simp (config := {decide := true}) [operands, Fragment.code,
    ld_operands, addi_operands, ret_operands, load_reg, reg_zero]

private theorem aligned_address (base : Addr) (offset : Nat)
    (evenBase : base.toNat % 2 = 0) (evenOffset : offset % 2 = 0) :
    (base + BitVec.ofNat 64 offset).toNat % 2 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), evenBase, evenOffset]

set_option linter.unusedSimpArgs false in
private theorem permission_preserved (op : LocalOp) (s : CPU) (p : Addr)
    (clean : s.mem.isLazyFree p = false) : (op.step s).mem.isLazyFree p = false := by
  cases op <;> try exact clean
  case branchNonnegative =>
    simp only [Crypto.AES128CTR.RISCV64.Op.step]
    split <;> exact clean
  case core inner =>
    cases inner <;> try exact clean
    case core inner =>
      cases inner <;> try exact clean
      case core inner =>
        cases inner <;> try exact clean
        case scalar ins =>
          obtain ⟨op, size⟩ := ins
          cases op <;> try exact clean
          case branch =>
            simp only [Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
              Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
            split <;> exact clean
          case store width src base offset =>
            cases width <;> simp [Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
              Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
              Width.store, Arm64.Memory.write64, Arm64.Memory.write32,
              Crypto.ARM64.Imported.lazy_write8, clean]

theorem Fragment.keeps_eager (fragment : Fragment) (s : CPU) (a : Addr)
    (ready : s.mem.isLazyFree a = false) : (fragment.run s).mem.isLazyFree a = false := by
  unfold Fragment.run
  induction fragment.code generalizing s with
  | nil => exact ready
  | cons op rest ih => exact ih _ (permission_preserved op s a ready)

private theorem permitted_step (op : LocalOp) (s : CPU) (a : Access)
    (before : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  let t := op.step s
  have check (f : Option Arm64.Perm → Bool) (start : Addr) (width : Nat) :
      t.mem.allPerm f start width = s.mem.allPerm f start width := by
    induction width generalizing start with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, show t.mem.perm start = s.mem.perm start from
        op.permissions s start, ih]
  have clean (start : Addr) (width : Nat) (good : s.mem.allNoLazyFree start width = true) :
      t.mem.allNoLazyFree start width = true := by
    induction width generalizing start with
    | zero => rfl
    | succ n ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at good ⊢
      exact ⟨permission_preserved op s start good.1, ih _ good.2⟩
  change a.permitted t.mem = true
  cases a <;> simp only [Access.permitted, Arm64.Memory.canExec, Arm64.Memory.canRead,
    Arm64.Memory.canWrite, check, Bool.and_eq_true] at before ⊢
  · exact before
  · exact ⟨before.1, before.2.1, clean _ _ before.2.2⟩
  · exact before


private theorem access_head (op : LocalOp) (s : CPU) :
    op.accesses s = Access.fetch s.pc op.width :: (op.accesses s).tail := by
  cases op <;> try rfl
  case core inner =>
    cases inner <;> try rfl
    case core inner =>
      cases inner <;> rfl


private theorem plan_all {base : Addr} (plan : List (Nat × LocalOp)) (s : CPU)
    (start : ∀ p, plan.head? = some p → s.pc = base + BitVec.ofNat 64 p.1)
    (layout : adjacent plan = true) {Granted : Access → Prop}
    (fetches : ∀ p ∈ plan, Granted (.fetch (base + BitVec.ofNat 64 p.1) p.2.width))
    (data : ∀ a ∈ (observed plan s).flatMap List.tail, Granted a) :
    ∀ e ∈ observed plan s, ∀ a ∈ e, Granted a := by
  induction plan generalizing s with
  | nil => simp [observed]
  | cons p tail ih =>
    intro event seen a hit
    change event ∈ p.2.accesses s :: observed tail (p.2.step s) at seen
    have pc := start p rfl
    rcases List.mem_cons.mp seen with rfl | later
    · rw [access_head] at hit
      rcases List.mem_cons.mp hit with rfl | operand
      · simpa only [pc] using fetches p List.mem_cons_self
      · exact data a (List.mem_append_left _ operand)
    · cases tail with
      | nil => simp [observed] at later
      | cons n rest =>
        obtain ⟨hop, remains⟩ := Bool.and_eq_true_iff.mp layout
        obtain ⟨straight, increase⟩ := Bool.and_eq_true_iff.mp hop
        have nextPC : ∀ x, (n :: rest).head? = some x →
            (p.2.step s).pc = base + BitVec.ofNat 64 x.1 := by
          intro x first
          obtain rfl := Option.some.inj first.symm
          rw [linear_pc _ straight, pc, BitVec.add_assoc, ← BitVec.ofNat_add, beq_iff_eq.mp increase]
        exact ih (p.2.step s) nextPC remains
          (fun x hx => fetches x (List.mem_cons_of_mem _ hx))
          (fun x hx => data x (List.mem_append_right _ hx)) event later a hit

private theorem serial_plan {binary : Binary} {base : Addr} {s : CPU}
    (plan : List (Nat × LocalOp)) (start : ∀ p, plan.head? = some p → s.pc = base + BitVec.ofNat 64 p.1)
    (baseAligned : base.toNat % 2 = 0)
    (sites : ∀ p ∈ plan, p.1 < 2^64 ∧ p.1 % 2 = 0 ∧ binary.decode p.1 = some p.2)
    (layout : adjacent plan = true)
    (grants : ∀ e ∈ observed plan s, ∀ a ∈ e, a.permitted s.mem = true) :
    CallerNative binary base s (observed plan s) (runOps (plan.map Prod.snd) s) := by
  induction plan generalizing s with
  | nil => exact .nil _
  | cons p tail ih =>
    have pc := start p rfl
    have ⟨limit, even, decode⟩ := sites p List.mem_cons_self
    have parsed : binary.decode ((s.pc - base).toNat) = some p.2 := by
      rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
      exact decode
    have safe : (p.2.accesses s).all (Access.permitted s.mem) = true :=
      List.all_eq_true.mpr (fun a ha => grants _ List.mem_cons_self a ha)
    refine .step parsed (pc ▸ aligned_address base p.1 baseAligned even) safe ?_
    cases tail with
    | nil => exact .nil _
    | cons n rest =>
      obtain ⟨hop, remains⟩ := Bool.and_eq_true_iff.mp layout
      obtain ⟨straight, increase⟩ := Bool.and_eq_true_iff.mp hop
      have nextPC : ∀ x, (n :: rest).head? = some x →
          (p.2.step s).pc = base + BitVec.ofNat 64 x.1 := by
        intro x first
        obtain rfl := Option.some.inj first.symm
        rw [linear_pc _ straight, pc, BitVec.add_assoc, ← BitVec.ofNat_add, beq_iff_eq.mp increase]
      refine ih nextPC (fun x hx => sites x (.tail _ hx)) remains ?_
      intro event here a accessible
      exact permitted_step p.2 s a (grants event (.tail _ here) a accessible)


def Fragment.entryOffset : Fragment → Nat
  | .header => 0
  | .mask => 102
  | .iv => 116
  | .masked => 162
  | .send => 174
  | .leave => 184

theorem Fragment.native (fragment : Fragment) (binary : Binary) (base : Addr) (s : CPU)
    (aligned : base.toNat % 2 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 fragment.entryOffset)
    (grants : ∀ e ∈ fragment.events s, ∀ a ∈ e, a.permitted s.mem = true) :
    CallerNative binary base s (fragment.events s) (fragment.run s) := by
  have sameOps : fragment.plan.map Prod.snd = fragment.code := by
    cases fragment <;> rfl
  change CallerNative binary base s (fragment.events s) (runOps fragment.code s)
  rw [← sameOps]
  apply serial_plan fragment.plan ?_ aligned ?_ ?_ grants
  · intro p first
    rw [pc]
    have start : (fragment.plan.head?.map Prod.fst) = some fragment.entryOffset := by
      cases fragment <;> rfl
    rw [first, Option.map_some] at start
    rw [Option.some.inj start]
  · intro p member
    have static : fragment.plan.all (fun x => decide (x.1 < 2^64 ∧ x.1 % 2 = 0)) = true := by
      cases fragment <;> decide +kernel
    have checked := of_decide_eq_true (List.all_eq_true.mp static p member)
    exact ⟨checked.1, checked.2, fragment.sites_decoded binary p member⟩
  · cases fragment <;> decide +kernel


theorem Fragment.all_accesses (fragment : Fragment) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 fragment.entryOffset)
    {Granted : Access → Prop}
    (fetches : ∀ p ∈ fragment.plan, Granted (.fetch (base + BitVec.ofNat 64 p.1) p.2.width))
    (data : ∀ a ∈ fragment.data s, Granted a) :
    ∀ e ∈ fragment.events s, ∀ a ∈ e, Granted a := by
  apply plan_all fragment.plan s ?_ ?_ fetches data
  · intro p first
    rw [pc]
    have start : (fragment.plan.head?.map Prod.fst) = some fragment.entryOffset := by
      cases fragment <;> rfl
    rw [first, Option.map_some] at start
    rw [Option.some.inj start]
  · cases fragment <;> decide +kernel

private theorem fragment_scalar (fragment : Fragment) :
    ∀ op ∈ fragment.code, ∃ instruction : Instruction,
      op = .core (.core (.core (.scalar instruction))) := by
  intro op member
  cases fragment <;> simp only [Fragment.code, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat (first | subst op; exact ⟨_, rfl⟩ | rcases member with member | member)

private theorem scalar_operand_tail (i : Instruction) (s : CPU) :
    ((Crypto.AES128CTR.RISCV64.Op.core (.core (.core (.scalar i)))).accesses s).tail =
      i.op.accesses s := rfl

theorem Fragment.frame (fragment : Fragment) (s : CPU) (a : Addr)
    (apart : ∀ access ∈ fragment.data s, ¬Discv5.Reseed.RISCV64.writesAddress a access) :
    (fragment.run s).mem.cells a = s.mem.cells a := by
  rw [Fragment.data_ops] at apart
  have keep (ops : List LocalOp) (t : CPU)
      (scalarOps : ∀ op ∈ ops, ∃ instruction : Instruction,
        op = .core (.core (.core (.scalar instruction))))
      (separate : ∀ access ∈ operands ops t, ¬Discv5.Reseed.RISCV64.writesAddress a access) :
      (runOps ops t).mem.cells a = t.mem.cells a := by
    induction ops generalizing t with
    | nil => rfl
    | cons head more ih =>
      obtain ⟨i, rfl⟩ := scalarOps head List.mem_cons_self
      have earlier := Discv5.Reseed.RISCV64.step_frame i t a (fun access member =>
        separate access (List.mem_append_left _ (by rwa [scalar_operand_tail])))
      have later := ih (i.step t) (fun op member => scalarOps op (List.mem_cons_of_mem _ member))
        (fun access member => separate access (List.mem_append_right _ member))
      exact later.trans earlier
  exact keep _ _ (fragment_scalar fragment) apart

open LeanRV64D Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

theorem Fragment.retire_with_peers (fragment : Fragment) (binary : Binary) (base : Addr) {s initial : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (state : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (aligned : base.toNat % 2 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 fragment.entryOffset)
    (loaded : binary.loaded base s)
    (readOnly : ∀ i < byteLength binary.chunks, s.mem.canWrite (base + BitVec.ofNat 64 i) 1 = false)
    (exec : initial.mem.canExec base (byteLength binary.chunks + 2) = true)
    (data : ∀ a ∈ fragment.data s, a.permitted s.mem = true)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = (fragment.events s).length) :
    ∃ final asts,
      ObservedPath layout ordinary initial m peers asts final (fragment.events s) ∧ VirtualState layout final (fragment.run s) ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial (fragment.run s) := by
  have executable {pc : Addr} {op : LocalOp} (decoded : binary.decode (pc - base).toNat = some op) :=
    Binary.fetch_permission (s := initial) exec decoded
  have allowed := fragment.all_accesses base s pc (fun p member => by
    have dec := fragment.sites_decoded binary p member
    have small : p.1 < 2^64 := by
      have h : fragment.plan.all (fun x => decide (x.1 < 2^64)) = true := by
        cases fragment <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h p member)
    have even : p.1 % 2 = 0 := by
      have h : fragment.plan.all (fun x => decide (x.1 % 2 = 0)) = true := by
        cases fragment <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h p member)
    have width : p.2.width ≤ 4 := by
      have h : fragment.plan.all (fun x => decide (x.2.width ≤ 4)) = true := by
        cases fragment <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h p member)
    have norm : (base + BitVec.ofNat 64 p.1 - base).toNat = p.1 := by
      rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    have first := ctr_same_exec rights (base + BitVec.ofNat 64 p.1) 4
    have whole := first.trans (executable (by rwa [norm]))
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
    refine ⟨aligned_address base p.1 aligned even, ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (allPerm_true_iff _ _ _ _).mp whole _ (by omega)) data
  exact (fragment.native binary base s aligned pc allowed).retire_with_peers loaded readOnly
    (fun _ _ h => executable h) platform state system rights metadata peers ticks

open Crypto.AES128CTR.RISCV64 (observations publicPath public_fragment public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow)

private theorem observed_ops (sites : List (Nat × LocalOp)) (s : CPU) :
    observed sites s = observations (sites.map Prod.snd) s := by
  induction sites generalizing s with
  | nil => rfl
  | cons p tail ih => simp only [observed, observations, List.map_cons, ih]

private theorem fragment_observations (fragment : Fragment) (s : CPU) :
    fragment.events s = observations fragment.code s := by
  rw [Fragment.events, observed_ops]
  have plan : fragment.plan.map Prod.snd = fragment.code := by cases fragment <;> rfl
  rw [plan]

def Fragment.publicInputs : Fragment → List Reg
  | .header => [0, 2, 10, 11]
  | .mask => [0, 2, 9, 18, 19, 26]
  | .iv => [0, 2, 9, 19, 26]
  | .masked => [0, 2, 9, 10, 19, 26]
  | .send => [0, 2, 9, 26]
  | .leave => [2]

def Fragment.publicOutputs : Fragment → List Reg
  | .header => [0, 2, 9, 10, 11, 12, 18, 19, 26]
  | .mask => [0, 2, 9, 10, 11, 12, 13, 18, 19, 26]
  | .iv => [0, 2, 9, 10, 11, 12, 19, 20, 26]
  | .masked => [0, 2, 9, 10, 11, 12, 19, 26]
  | .send => [0, 2, 9, 10, 11, 26]
  | .leave => []

theorem Fragment.public_trace {s t : CPU} (fragment : Fragment)
    (same : PublicFlow fragment.publicInputs s t) :
    fragment.events s = fragment.events t := by
  rw [fragment_observations, fragment_observations]
  cases fragment
  case leave =>
    have ops : Fragment.leave.code = Fragment.leave.code.take 14 ++ [scalar .ret 2] := rfl
    rw [ops]
    exact public_final_fetch (by decide +kernel) same (fun _ => rfl)
  all_goals exact (public_fragment (selected := []) (by decide +kernel) same).1

theorem Fragment.public_outputs {s t : CPU} {fragment : Fragment}
    (live : fragment ≠ .leave) (same : PublicFlow fragment.publicInputs s t) :
    PublicFlow fragment.publicOutputs (fragment.run s) (fragment.run t) := by
  cases fragment
  case leave => exact False.elim (live rfl)
  all_goals exact (public_fragment (selected := Fragment.publicOutputs _) (by decide +kernel) same).2

end Discv5.SendWhoareyou.RISCV64
