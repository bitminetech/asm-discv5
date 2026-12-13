import ImportedProofs.Secp256k1LiftX.X86_64.Linked
import ImportedProofs.Secp256k1LiftX.X86_64.Coordinate
import Proofs.P256ModPow.X86CopyAccess

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect execute_append immediate immediate_effect)
open Crypto.X25519.Invert.X86_64 (copyPrefix copy_prefix)
open Crypto.P256.ModPow.X86_64 (copy_control)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

def storeInput : List Instr :=
  [saveWord .rsp 0 .r8 4, saveWord .rsp 8 .r9 5, saveWord .rsp 16 .r10 5, saveWord .rsp 24 .r11 5]

def literal (offset : Nat) (word : Val) : Instr :=
  ⟨.mov .q (.mem (fromReg .rsp (BitVec.ofNat 64 offset))) (.imm word), 12⟩

def storeOne : List Instr := [literal 128 1, literal 136 0, literal 144 0, literal 152 0]
def storeZero : List Instr := [literal 160 0, literal 168 0, literal 176 0, literal 184 0]
def publishY : List Instr := copyPrefix .rsp .rbx 64 32 (fun _ => 5) (fun _ => 4) 4
def publishZ : List Instr := copyPrefix .r15 .rbx 40 64 (fun _ => 4) (fun _ => 4) 4
def publish : List Instr := publishY ++ publishZ ++ [immediate .rax 0]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem writes_code_matches :
    ((instructions.drop 33).take 4).mapM decodeChunk = some storeInput ∧
      byteLength (instructions.take 33) = 0x78 ∧
    ((instructions.drop 80).take 4).mapM decodeChunk = some storeOne ∧
      byteLength (instructions.take 80) = 0x14b ∧
    ((instructions.drop 93).take 4).mapM decodeChunk = some storeZero ∧
      byteLength (instructions.take 93) = 0x1a1 ∧
    ((instructions.drop 102).take 17).mapM decodeChunk = some publish ∧
      byteLength (instructions.take 102) = 0x1eb ∧ byteLength (instructions.take 119) = 0x234 := by
  decide +kernel

structure LocalWrite (s t : Cpu) (offset : Val) (words : Words) (length : Val) : Prop where
  memory : t.mem = writes s.mem (s.regs.get .rsp + offset) (Crypto.Kzg.FrMul.X86_64.outputWord words) 4
  registers : t.regs = s.regs
  pc : t.rip = s.rip + length
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem literal_effect (s : Cpu) (offset : Nat) (word : Val) (live : s.ms = none) :
    step (literal offset word) s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 offset) word,
              rip := s.rip + 12#64} := by
  simp [literal, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Value.trunc_q, Ea.addr, Ea.offset, fromReg]

set_option linter.unusedSimpArgs false in
theorem input_store (s : Cpu) (live : s.ms = none) :
    LocalWrite s (execute storeInput s) 0 (limbs s) 19 := by
  constructor <;> simp only [storeInput, execute, List.foldl_cons, List.foldl_nil,
    save_word_effect, live, writes, limbs, Crypto.Kzg.FrMul.X86_64.outputWord,
    Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem one_store (s : Cpu) (live : s.ms = none) :
    LocalWrite s (execute storeOne s) 128 ⟨1, 0, 0, 0⟩ 48 := by
  constructor <;> simp only [storeOne, execute, List.foldl_cons, List.foldl_nil,
    literal_effect, live, writes, Crypto.Kzg.FrMul.X86_64.outputWord,
    Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]

set_option linter.unusedSimpArgs false in
theorem zero_store (s : Cpu) (live : s.ms = none) :
    LocalWrite s (execute storeZero s) 160 ⟨0, 0, 0, 0⟩ 48 := by
  constructor <;> simp only [storeZero, execute, List.foldl_cons, List.foldl_nil,
    literal_effect, live, writes, Crypto.Kzg.FrMul.X86_64.outputWord,
    Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]

structure PublishSeparation (s : Cpu) : Prop where
  y : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.regs.get .rsp + BitVec.ofNat 64 (64 + 8 * i) + BitVec.ofNat 64 j.val - (s.regs.get .rbx + 32#64)).toNat
  zFromY : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.regs.get .r15 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val - (s.regs.get .rbx + 32#64)).toNat
  zFromZ : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.regs.get .r15 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val - (s.regs.get .rbx + 64#64)).toNat

def publishedY (s : Cpu) : Mem := writes s.mem (s.regs.get .rbx + 32#64)
  (fun i => s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (64 + 8 * i))) 4

def publishedMemory (s : Cpu) : Mem := writes (publishedY s) (s.regs.get .rbx + 64#64)
  (fun i => s.mem.readSize .q (s.regs.get .r15 + BitVec.ofNat 64 (40 + 8 * i))) 4

theorem writes_congr (m : Mem) (p : Val) (a b : Nat → Val) (n : Nat)
    (same : ∀ i < n, a i = b i) : writes m p a n = writes m p b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writes, writes, ih (fun i hi => same i (by omega)), same n (by omega)]

structure Published (s t : Cpu) : Prop where
  memory : t.mem = publishedMemory s
  registers : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  status : t.regs.get .rax = 0
  pc : t.rip = s.rip + 73#64
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem publish_effect (s : Cpu) (live : s.ms = none) (apart : PublishSeparation s) :
    Published s (execute publish s) := by
  let first := execute publishY s
  let second := execute publishZ first
  have y := copy_prefix s .rsp .rbx 64 32 (fun _ => 5) (fun _ => 4) 4 live (by decide) (by decide) apart.y
  have keep := y.regs
  have firstMem : first.mem = publishedY s := y.memory
  have separate (i : Nat) (hi : i < 4) (j : Fin 8) :
      32 ≤ (first.regs.get .r15 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val -
        (first.regs.get .rbx + 64#64)).toNat := by
    rw [show first.regs.get .r15 = _ from keep .r15 (by decide), show first.regs.get .rbx = _ from keep .rbx (by decide)]
    exact apart.zFromZ i hi j
  have z := copy_prefix first .r15 .rbx 40 64 (fun _ => 4) (fun _ => 4) 4 y.live (by decide) (by decide) separate
  have secondMem : second.mem = publishedMemory s := by
    rw [show second.mem = _ from z.memory, show first.regs.get .r15 = _ from keep .r15 (by decide),
      show first.regs.get .rbx = _ from keep .rbx (by decide), publishedMemory, ← firstMem]
    apply writes_congr
    intro i hi
    rw [firstMem, publishedY, byteView_read64, writes_byteView, byteView_read64]
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ (apart.zFromY i hi j)
  have firstPC : first.rip = s.rip + 36#64 :=
    (copy_control s .rsp .rbx 64 32 (fun _ => 5) (fun _ => 4) 4 live (by decide)).pc
  have secondPC : second.rip = first.rip + 32#64 :=
    (copy_control first .r15 .rbx 40 64 (fun _ => 4) (fun _ => 4) 4 y.live (by decide)).pc
  have done : execute publish s = step (immediate .rax 0) second := by
    simp [publish, execute, first, second]
  have secondLive : second.ms = none := z.live
  rw [done, immediate_effect second .rax 0 (by decide) secondLive]
  refine ⟨secondMem, ?_, ?_, ?_, secondLive⟩
  · intro r away
    change (second.regs.set .rax 0).get r = _
    rw [Regs.get_set_ne _ _ _ _ away.symm]
    exact (z.regs r away).trans (keep r away)
  · exact Regs.get_set_same second.regs .rax (0 : Val)
  · change second.rip + 5#64 = _
    rw [secondPC, firstPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1LiftX.X86_64
