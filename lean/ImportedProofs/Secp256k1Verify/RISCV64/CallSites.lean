import ImportedProofs.Secp256k1Verify.RISCV64.Replay

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.P256.ModPow.RISCV64 (run)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

inductive Child
  | mul | power | scalar | add | affine
deriving DecidableEq, Repr

def Child.entryOffset : Child → Nat
  | .mul => 0x1180
  | .power => 0x10b0
  | .scalar => 0xa20
  | .add => 0xb80
  | .affine => 0x1010

inductive Site
  | encodeS | inverse | encodeHash | scaleHash | decodeU1 | encodeR | scaleR | decodeU2
  | generatorProduct | keyProduct | sum | normalize
deriving DecidableEq, Repr

def Site.child : Site → Child
  | .inverse => .power
  | .generatorProduct | .keyProduct => .scalar
  | .sum => .add
  | .normalize => .affine
  | _ => .mul

def Site.offset : Site → Nat
  | .encodeS => 0x5ce
  | .inverse => 0x5e0
  | .encodeHash => 0x5ec
  | .scaleHash => 0x5f8
  | .decodeU1 => 0x604
  | .encodeR => 0x610
  | .scaleR => 0x61c
  | .decodeU2 => 0x628
  | .generatorProduct => 0x632
  | .keyProduct => 0x63c
  | .sum => 0x646
  | .normalize => 0x64e

def Site.destination : Site → Nat
  | .encodeS | .encodeHash | .encodeR => 736
  | .inverse => 640
  | .scaleHash | .decodeU1 => 672
  | .scaleR | .decodeU2 => 704
  | .generatorProduct => 192
  | .keyProduct => 288
  | .sum => 384
  | .normalize => 480

def Site.operand : Site → Nat
  | .encodeS => 576
  | .inverse | .scaleHash | .scaleR => 736
  | .encodeHash => 608
  | .decodeU1 | .generatorProduct => 672
  | .encodeR => 544
  | .decodeU2 | .keyProduct => 704
  | .sum => 192
  | .normalize => 384

def Site.other : Site → Nat
  | .encodeS | .encodeHash | .encodeR => 800
  | .scaleHash | .scaleR => 640
  | .decodeU1 | .decodeU2 => 768
  | .generatorProduct => 96
  | .keyProduct => 0
  | .sum => 288
  | .inverse | .normalize => 0

def stackAddress (dst : Reg) (off : Nat) : Op :=
  scalar (.addi dst 2 (BitVec.ofNat 64 off)) 2

def Site.arguments (site : Site) : List Op :=
  [stackAddress 10 site.destination, stackAddress 11 site.operand] ++
    match site.child with
    | .mul => [stackAddress 12 site.other, scalar (.add 13 0 25) 2]
    | .power => [scalar (.auipc 12 0x1000) 4, scalar (.addi 12 12 0x372) 4, scalar (.add 13 0 25) 2]
    | .scalar => [if site = .keyProduct then scalar (.add 12 0 2) 2 else stackAddress 12 site.other]
    | .add => [stackAddress 12 site.other]
    | .affine => []

def Site.argumentWidth (site : Site) : Nat :=
  match site.child with
  | .mul => 8
  | .power => 14
  | .scalar | .add => 6
  | .affine => 4

def Site.argumentOffset (site : Site) : Nat := site.offset - site.argumentWidth
def Site.branch (site : Site) : Op :=
  .core (.core (.core (.core (.jal 1 (BitVec.ofNat 64 (site.child.entryOffset - site.offset))))))

theorem Site.checked (site : Site) :
    checkFragment (images 0) .verify site.argumentOffset (site.arguments ++ [site.branch]) = true := by
  cases site <;> decide +kernel

structure CallOperands (site : Site) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 site.child.entryOffset
  link : t.reg 1 = base + BitVec.ofNat 64 (site.offset + 4)
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  destination : t.reg 10 = s.reg 2 + BitVec.ofNat 64 site.destination
  first : t.reg 11 = s.reg 2 + BitVec.ofNat 64 site.operand
  second : t.reg 12 = match site.child with
    | .power => base + BitVec.ofNat 64 inverseExponentOffset
    | .affine => s.reg 12
    | _ => s.reg 2 + BitVec.ofNat 64 site.other
  modulus : t.reg 13 = match site.child with
    | .mul | .power => s.reg 25
    | _ => s.reg 13
  output : t.reg 20 = s.reg 20
  orderPtr : t.reg 25 = s.reg 25

private theorem with_pc_reg (s : CPU) (pc value : Addr) (dst r : Reg) :
    (CPU.mk pc (s.put dst value).regs s.mem).reg r = (s.put dst value).reg r := rfl

set_option linter.unusedSimpArgs false in
theorem Site.operands (site : Site) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.argumentOffset) :
    CallOperands site base s (run (site.arguments ++ [site.branch]) s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [Site.arguments, Site.offset, Site.argumentOffset, Site.branch,
      Site.argumentWidth, Site.child, Child.entryOffset, inverseExponentOffset, Site.destination, Site.operand,
      Site.other, stackAddress, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put, with_pc_reg, show s.reg 0#5 = 0#64 from reg_zero s, pc,
      BitVec.add_assoc]
  all_goals simp [CPU.reg, CPU.put, CPU.advance]

end Discv5.Imported.Secp256k1Verify.RISCV64
