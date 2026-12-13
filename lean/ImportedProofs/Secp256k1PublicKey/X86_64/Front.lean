import ImportedProofs.Secp256k1PublicKey.X86_64.Validation
import Proofs.P256PointLoad.X86Coordinates
import Proofs.HMACSHA256.X86Frame

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Keccak256 (byteLength)

def readWord (reg : GPR) (off : Val) (len : Nat) : List Instr :=
  [⟨.mov .q (.reg reg) (.mem (fromReg .rbx off)), len⟩, ⟨.bswap .q reg, 3⟩]

def readScalar : List Instr :=
  readWord .r11 0 3 ++ readWord .r10 8 4 ++ readWord .r9 16 4 ++ readWord .r8 24 4

def orderAddress : Instr := ⟨.lea .q .rdx {ripRel := true, disp := 0x24d7#64}, 7⟩

theorem front_code :
    ((instructions.drop 9).take 9).mapM decodeChunk = some (readScalar ++ [orderAddress]) ∧
    byteLength (instructions.take 9) = 0x17 := by decide +kernel

def loadedWord (s : Cpu) (reg : GPR) (off : Val) (len : Nat) : Cpu :=
  { s with
    regs := s.regs.set reg (Crypto.Kzg.FrFromDigest.decodeWord (byteView s.mem)
      (s.regs.get .rbx + off))
    rip := s.rip + BitVec.ofNat 64 (len + 3) }

set_option linter.unusedSimpArgs false in
theorem read_word (s : Cpu) (reg : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    execute (readWord reg off len) s = loadedWord s reg off len := by
  simp only [readWord, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp [loadedWord, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Value.writeView, Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.set_set_same,
    reverse_word, ← reverse_load_word, byteView_read64, BitVec.ofNat_add, BitVec.add_assoc]

structure ScalarRead (s t : Cpu) : Prop where
  scalar : limbs t = digestWords (byteView s.mem) (s.regs.get .rbx)
  mem : t.mem = s.mem
  pc : t.rip = s.rip + 27#64
  live : t.ms = s.ms
  regs : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r

theorem read_scalar (s : Cpu) (live : s.ms = none) : ScalarRead s (execute readScalar s) := by
  simp only [readScalar, execute_append, read_word, loadedWord, live]
  constructor <;> simp (config := {decide := true}) [limbs, digestWords, Regs.get_set_same,
    Regs.get_set_ne, BitVec.add_assoc, live]
  intro r a b c d
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)

def reserve : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 296), 7⟩
def moveInput : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
def moveOutput : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩

def enter : List Instr :=
  saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++ [reserve, moveInput, moveOutput]

theorem enter_code : (instructions.take 9).mapM decodeChunk = some enter := by decide +kernel

def saveState (s : Cpu) : Cpu := saveSlots.foldl saveRegister s

def reserveState (s : Cpu) : Cpu := {
  s with
  regs := s.regs.set .rsp (s.regs.get .rsp - 296)
  flags := Flags.sub .q (s.regs.get .rsp) 296 s.flags
  rip := s.rip + 7 }

private theorem reserve_effect (s : Cpu) (live : s.ms = none) :
    step reserve s = reserveState s := by
  rw [reserve, step_sub_reg_imm _ _ _ live, Value.writeView_q, Value.trunc_q]
  simp [reserveState, Cpu.getReg, Flags.subResult, Value.trunc_q]

private def moveReg (s : Cpu) (dst src : GPR) : Cpu :=
  {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3}

set_option linter.unusedSimpArgs false in
private theorem move_reg (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s = moveReg s dst src := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Value.writeView_q, Value.trunc_q, moveReg, Cpu.setRip, Cpu.setReg,
    Cpu.getReg]

structure Entered (s t : Cpu) : Prop where
  scalar : t.regs.get .rbx = s.regs.get .rdi
  output : t.regs.get .rbp = s.regs.get .rsi
  memory : t.mem = (saveState s).mem
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  pc : t.rip = s.rip + 23#64
  live : t.ms = s.ms

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem enter_effect (s : Cpu) (live : s.ms = none) : Entered s (execute enter s) := by
  rw [enter, execute_append]
  have saves : execute (saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩)) s =
      saveState s := run_save_registers saveSlots s live
  rw [saves]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [reserve_effect _ (show (saveState s).ms = none from live)]
  unfold moveOutput moveInput
  rw [move_reg _ .rbx .rdi (show (reserveState (saveState s)).ms = none from live),
    move_reg _ .rbp .rsi (show (moveReg (reserveState (saveState s)) .rbx .rdi).ms = none from live)]
  constructor <;> simp (config := {decide := true}) [moveReg, reserveState, saveState,
    saveSlots, saveRegister, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.sub_sub]

structure OrderAddress (s t : Cpu) : Prop where
  table : t.regs.get .rdx = s.rip + 0x24de#64
  pc : t.rip = s.rip + 7#64
  memory : t.mem = s.mem
  live : t.ms = s.ms
  regs : ∀ r, r ≠ .rdx → t.regs.get r = s.regs.get r

set_option linter.unusedSimpArgs false in
theorem order_address (s : Cpu) (live : s.ms = none) : OrderAddress s (step orderAddress s) := by
  constructor <;> simp (config := {decide := true}) [orderAddress, X86.step, Cpu.stopped, live,
    Op.lockIllegal, Ea.addr, Ea.offset, Value.writeView_q, Cpu.setReg, Cpu.setRip, Regs.get_set_same,
    BitVec.add_assoc]
  intro r apart
  exact Regs.get_set_ne _ _ _ _ (Ne.symm apart)

open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.Kzg.FrMul.X86_64 (observe pushInstruction push_observe)

private theorem pushes_observed (slots : List (GPR × Nat)) (s : Cpu) :
    publicEvents (slots.map pushInstruction) s = observe (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (s.rip, pushInstruction slot, (Crypto.Poly1305.X86_64.localAccesses s (pushInstruction slot)).getD []) ::
        publicEvents (tail.map pushInstruction) (step (pushInstruction slot) s) =
      (s.rip, pushInstruction slot, (Crypto.Kzg.FrMul.X86_64.dataAccesses s (pushInstruction slot)).getD []) ::
        observe (tail.map pushInstruction) (step (pushInstruction slot) s)
    rw [ih]
    rfl

set_option maxHeartbeats 4500000 in
theorem enter_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : publicEvents enter s = publicEvents enter t := by
  have body : enter = saveSlots.map pushInstruction ++ [reserve, moveInput, moveOutput] := rfl
  rw [body, publicEvents_append, publicEvents_append, pushes_observed, pushes_observed,
    push_observe saveSlots ls lt pc sp]
  rw [show execute (saveSlots.map pushInstruction) s = saveState s from run_save_registers saveSlots s ls,
    show execute (saveSlots.map pushInstruction) t = saveState t from run_save_registers saveSlots t lt]
  simp only [publicEvents]
  rw [reserve_effect _ (by exact ls), reserve_effect _ (by exact lt)]
  rw [show step moveInput (reserveState (saveState s)) = moveReg (reserveState (saveState s)) .rbx .rdi
      from move_reg _ _ _ (by exact ls),
    show step moveInput (reserveState (saveState t)) = moveReg (reserveState (saveState t)) .rbx .rdi
      from move_reg _ _ _ (by exact lt)]
  simp [moveReg, reserveState, saveState, saveSlots, saveRegister, pc,
    reserve, moveInput, moveOutput, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

set_option linter.unusedSimpArgs false in
private theorem read_word_public {s t : Cpu} (reg : GPR) (off : Val) (len : Nat)
    (pc : s.rip = t.rip) (key : s.regs.get .rbx = t.regs.get .rbx) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (readWord reg off len) s = publicEvents (readWord reg off len) t := by
  simp only [readWord, publicEvents]
  rw [step_mov_reg_mem _ _ _ ls rfl, step_mov_reg_mem _ _ _ lt rfl]
  simp (config := {decide := true}) [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, pc, key]

private def readWords : List (GPR × Val × Nat) → List Instr
  | [] => []
  | (r, off, len) :: tail => readWord r off len ++ readWords tail

private theorem read_words_public (ops : List (GPR × Val × Nat)) {s t : Cpu}
    (allowed : ∀ op ∈ ops, op.1 ≠ GPR.rbx) (pc : s.rip = t.rip)
    (key : s.regs.get .rbx = t.regs.get .rbx) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (readWords ops) s = publicEvents (readWords ops) t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op tail ih =>
    rcases op with ⟨r, off, len⟩
    rw [readWords, publicEvents_append, publicEvents_append, read_word_public r off len pc key ls lt,
      read_word s r off len ls, read_word t r off len lt]
    have apart := allowed (r, off, len) List.mem_cons_self
    have branch := ih (s := loadedWord s r off len) (t := loadedWord t r off len)
      (fun op hit => allowed op (List.mem_cons_of_mem _ hit))
      (by simp [loadedWord, pc]) (by simp [loadedWord, Regs.get_set_ne, apart, key]) ls lt
    rw [branch]

theorem read_scalar_public {s t : Cpu} (pc : s.rip = t.rip)
    (key : s.regs.get .rbx = t.regs.get .rbx) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents readScalar s = publicEvents readScalar t := by
  exact read_words_public [(.r11, 0, 3), (.r10, 8, 4), (.r9, 16, 4), (.r8, 24, 4)]
    (by decide +kernel) pc key ls lt

end Discv5.Imported.Secp256k1PublicKey.X86_64
