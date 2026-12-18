import ImportedProofs.Secp256k1ECDH.X86_64.Validation
import Proofs.P256PointLoad.X86Coordinates
import Proofs.HMACSHA256.X86Frame

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open Secp256k1PublicKey.X86_64 (decodeChunk)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Keccak256 (byteLength)

def readWord (reg : GPR) (off : Val) (len : Nat) : List Instr :=
  [⟨.mov .q (.reg reg) (.mem (fromReg .rbp off)), len⟩, ⟨.bswap .q reg, 3⟩]

def readScalar : List Instr :=
  readWord .r11 0 4 ++ readWord .r10 8 4 ++ readWord .r9 16 4 ++ readWord .r8 24 4

def orderAddress : Instr := ⟨.lea .q .rdx {ripRel := true, disp := 0x223e#64}, 7⟩

theorem front_code :
    ((instructions.drop 15).take 9).mapM decodeChunk = some (readScalar ++ [orderAddress]) ∧
    byteLength (instructions.take 15) = 0x2f := by decide +kernel

def loadedWord (s : Cpu) (reg : GPR) (off : Val) (len : Nat) : Cpu :=
  { s with
    regs := s.regs.set reg (Crypto.Kzg.FrFromDigest.decodeWord (byteView s.mem)
      (s.regs.get .rbp + off))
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
  scalar : limbs t = digestWords (byteView s.mem) (s.regs.get .rbp)
  mem : t.mem = s.mem
  pc : t.rip = s.rip + 28#64
  live : t.ms = s.ms
  regs : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r

theorem read_scalar (s : Cpu) (live : s.ms = none) : ScalarRead s (execute readScalar s) := by
  simp only [readScalar, execute_append, read_word, loadedWord, live]
  constructor <;> simp (config := {decide := true}) [limbs, digestWords, Regs.get_set_same,
    Regs.get_set_ne, BitVec.add_assoc, live]
  intro r a b c d
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

structure OrderAddress (s t : Cpu) : Prop where
  table : t.regs.get .rdx = s.rip + 0x2245#64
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
private theorem read_word_public {s t : Cpu} (reg : GPR) (off : Val) (len : Nat)
    (pc : s.rip = t.rip) (key : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (readWord reg off len) s = publicEvents (readWord reg off len) t := by
  simp only [readWord, publicEvents]
  rw [step_mov_reg_mem _ _ _ ls rfl, step_mov_reg_mem _ _ _ lt rfl]
  simp (config := {decide := true}) [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, pc, key]

private def readWords : List (GPR × Val × Nat) → List Instr
  | [] => []
  | (r, off, len) :: tail => readWord r off len ++ readWords tail

private theorem read_words_public (ops : List (GPR × Val × Nat)) {s t : Cpu}
    (allowed : ∀ op ∈ ops, op.1 ≠ GPR.rbp) (pc : s.rip = t.rip)
    (key : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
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
    (key : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents readScalar s = publicEvents readScalar t := by
  exact read_words_public [(.r11, 0, 4), (.r10, 8, 4), (.r9, 16, 4), (.r8, 24, 4)]
    (by decide +kernel) pc key ls lt

end Discv5.Imported.Secp256k1ECDH.X86_64
