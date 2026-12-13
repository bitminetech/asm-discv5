import ImportedProofs.Secp256k1LiftX.RISCV64.Linked

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (Images Replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations)
open Crypto.P256.ModPow.RISCV64 (move run)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

inductive CallSite where
  | encode | squareX | cube | radicand | candidate | squareY | decode | negate
  deriving DecidableEq

def CallSite.startOffset : CallSite → Nat
  | .encode => 0x1b2
  | .squareX => 0x1c0
  | .cube => 0x1cc
  | .radicand => 0x1d8
  | .candidate => 0x1ea
  | .squareY => 0x1fc
  | .decode => 0x240
  | .negate => 0x262

def CallSite.callOffset : CallSite → Nat
  | .encode => 0x1bc
  | .squareX => 0x1c8
  | .cube => 0x1d4
  | .radicand => 0x1e6
  | .candidate => 0x1f8
  | .squareY => 0x204
  | .decode => 0x248
  | .negate => 0x26a

def CallSite.target : CallSite → Routine
  | .radicand => .add
  | .candidate => .power
  | .negate => .subtract
  | _ => .multiply

private def stackArg (r : Reg) (offset : Addr) : Op := scalar (.addi r 2 offset) 2

def CallSite.prepare (site : CallSite) : List Op :=
  (match site with
  | .encode => [move 10 9, move 11 2, scalar (.addi 12 27 72#64) 4]
  | .squareX => [stackArg 10 32#64, move 11 9, move 12 9]
  | .cube => [stackArg 10 32#64, stackArg 11 32#64, move 12 9]
  | .radicand => [stackArg 10 32#64, stackArg 11 32#64,
      scalar (.auipc 12 4096#64) 4, scalar (.addi 12 12 (-68#64)) 4]
  | .candidate => [stackArg 10 64#64, stackArg 11 32#64,
      scalar (.auipc 12 4096#64) 4, scalar (.addi 12 12 (-22#64)) 4]
  | .squareY => [stackArg 10 96#64, stackArg 11 64#64, stackArg 12 64#64]
  | .decode => [stackArg 10 96#64, stackArg 11 64#64, stackArg 12 128#64]
  | .negate => [stackArg 10 64#64, stackArg 11 160#64, stackArg 12 64#64]) ++ [move 13 27]

def CallSite.op (site : CallSite) : Op :=
  .core (aesCall (BitVec.ofNat 64 (site.target.offset - site.callOffset)))

def CallSite.code (site : CallSite) : List Op := site.prepare ++ [site.op]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem CallSite.code_checked (site : CallSite) (base : Addr) :
    checkFragment (images base) .lift site.startOffset site.code = true := by
  have address_independent (offset : Nat) (ops : List Op) :
      checkFragment (images base) .lift offset ops =
        checkFragment (images 0) .lift offset ops := by
    induction ops generalizing offset with
    | nil => rfl
    | cons op tail ih =>
      rw [checkFragment, checkFragment, ih]
      rfl
  rw [address_independent]
  cases site <;> decide +kernel

def CallSite.pointers (site : CallSite) (s : CPU) : Addr × Addr × Addr :=
  let sp := s.reg 2
  let out := s.reg 9
  match site with
  | .encode => (out, sp, s.reg 27 + 72#64)
  | .squareX => (sp + 32#64, out, out)
  | .cube => (sp + 32#64, sp + 32#64, out)
  | .radicand => (sp + 32#64, sp + 32#64, s.pc + 4032#64)
  | .candidate => (sp + 64#64, sp + 32#64, s.pc + 4078#64)
  | .squareY => (sp + 96#64, sp + 64#64, sp + 64#64)
  | .decode => (sp + 96#64, sp + 64#64, sp + 128#64)
  | .negate => (sp + 64#64, sp + 160#64, sp + 64#64)

structure Prepared (site : CallSite) (s t : CPU) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.callOffset - site.startOffset)
  destination : t.reg 10 = (site.pointers s).1
  left : t.reg 11 = (site.pointers s).2.1
  right : t.reg 12 = (site.pointers s).2.2
  modulus : t.reg 13 = s.reg 27
  stack : t.reg 2 = s.reg 2
  output : t.reg 9 = s.reg 9
  input : t.reg 18 = s.reg 18
  parity : t.reg 19 = s.reg 19
  pool : t.reg 27 = s.reg 27
  memory : t.mem = s.mem

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem prepare_effect (site : CallSite) (s : CPU) : Prepared site s (run site.prepare s) := by
  cases site <;> constructor <;> simp (config := {decide := true}) [CallSite.prepare,
    CallSite.startOffset, CallSite.callOffset, CallSite.pointers, run, stackArg, move, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc]
  exact Crypto.RISCV64.reg_zero s

structure EnteredChild (site : CallSite) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = (images base).address site.target
  link : t.reg 1 = base + BitVec.ofNat 64 (site.callOffset + 4)
  destination : t.reg 10 = (site.pointers s).1
  left : t.reg 11 = (site.pointers s).2.1
  right : t.reg 12 = (site.pointers s).2.2
  modulus : t.reg 13 = s.reg 27
  stack : t.reg 2 = s.reg 2
  output : t.reg 9 = s.reg 9
  input : t.reg 18 = s.reg 18
  parity : t.reg 19 = s.reg 19
  pool : t.reg 27 = s.reg 27
  memory : t.mem = s.mem

theorem CallSite.enters (site : CallSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.startOffset) : EnteredChild site base s (run site.code s) := by
  let args := run site.prepare s
  have setup := prepare_effect site s
  have loc : args.pc = base + BitVec.ofNat 64 site.callOffset := by
    rw [show args.pc = _ from setup.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases site <;> rfl
  have call : run site.code s = { args.put 1#5 (args.pc + 4#64) with
      pc := args.pc + BitVec.ofNat 64 (site.target.offset - site.callOffset) } := by
    unfold CallSite.code
    have appended : run (site.prepare ++ [site.op]) s = site.op.step args := by
      simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil, args]
    rw [appended, CallSite.op, Op.step, aes_call_effect]
  rw [call]
  have reg (r : Reg) (zero : r ≠ 0) (link : r ≠ 1#5) :
      (args.put 1#5 (args.pc + 4#64)).reg r = args.reg r := by
    rw [Crypto.RISCV64.reg_put, if_neg zero, if_neg link]
  refine ⟨?_, ?_, (reg 10 (by decide) (by decide)).trans setup.destination,
    (reg 11 (by decide) (by decide)).trans setup.left, (reg 12 (by decide) (by decide)).trans setup.right,
    (reg 13 (by decide) (by decide)).trans setup.modulus, (reg 2 (by decide) (by decide)).trans setup.stack,
    (reg 9 (by decide) (by decide)).trans setup.output,
    (reg 18 (by decide) (by decide)).trans setup.input,
    (reg 19 (by decide) (by decide)).trans setup.parity,
    (reg 27 (by decide) (by decide)).trans setup.pool, setup.memory⟩
  · change args.pc + BitVec.ofNat 64 (site.target.offset - site.callOffset) = _
    rw [loc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases site <;> rfl
  · change (args.put 1#5 (args.pc + 4#64)).reg 1 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (1 : Reg) ≠ 0),
      if_pos (by decide : (1 : Reg) = 1#5), loc, BitVec.ofNat_add]
    exact BitVec.add_assoc _ _ _

end Discv5.Imported.Secp256k1LiftX.RISCV64
