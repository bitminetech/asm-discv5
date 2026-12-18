import Proofs.Discv5DeriveKeysRISCV64Blocks

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def Setup.prepare (b : Setup) (s : CPU) : CPU := b.code.foldl (fun state op => op.step state) s

def Setup.arguments (s : CPU) : Setup → BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  | .salt => (s.reg 2 + 200#64, s.reg 19, 63, s.reg 13, s.reg 14)
  | .extract => (s.reg 2 + 176#64, s.reg 2 + 112#64, s.reg 2 + 264#64, s.reg 2 + 424#64, s.reg 14)
  | .label => (s.reg 2 + 480#64, s.pc - 224#64, 26, s.reg 13, s.reg 14)
  | .ids => (s.reg 10, s.reg 20, 64, s.reg 13, s.reg 14)
  | .expand => (s.reg 2 + 400#64, s.reg 2 + 456#64, s.reg 2 + 576#64, s.reg 2 + 584#64, s.reg 2 + 808#64)

def Setup.memory (s : CPU) (b : Setup) :=
  match b with
  | .salt =>
    let m := Width.double.store s.mem (s.reg 2 + 192#64) 63
    let m := Width.double.store m (s.reg 2 + 176#64) 88
    let m := Width.double.store m (s.reg 2 + 184#64) 24
    m
  | .extract =>
    let m := Width.double.store s.mem (s.reg 2 + 264#64) 136
    let m := Width.double.store m (s.reg 2 + 416#64) 32
    let m := Width.double.store m (s.reg 2 + 400#64) 56
    let m := Width.double.store m (s.reg 2 + 408#64) 24
    m
  | .label =>
    let m := Width.double.store s.mem (s.reg 2 + 472#64) 90
    let m := Width.double.store m (s.reg 2 + 456#64) 120
    let m := Width.double.store m (s.reg 2 + 464#64) 24
    m
  | .ids => s.mem
  | .expand =>
    let m := Width.double.store s.mem (s.reg 2 + 576#64) 32
    let m := Width.double.store m (s.reg 2 + 584#64) 224
    let m := Width.double.store m (s.reg 2 + 824#64) 0
    let m := Width.double.store m (s.reg 2 + 808#64) 56
    let m := Width.double.store m (s.reg 2 + 816#64) 24
    m

def Setup.length : Setup → Nat
  | .salt => 34
  | .extract => 40
  | .label => 38
  | .ids => 6
  | .expand => 48

structure Prepared (b : Setup) (s t : CPU) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 b.length
  stack : t.reg 2 = s.reg 2
  args : (t.reg 10, t.reg 11, t.reg 12, t.reg 13, t.reg 14) = b.arguments s
  held : (t.reg 9, t.reg 18, t.reg 19, t.reg 20, t.reg 21) =
    (s.reg 9, s.reg 18, s.reg 19, s.reg 20, s.reg 21)
  memory : t.mem = b.memory s

theorem Setup.length_eq (b : Setup) : b.offset + b.length = b.edge.offset := by
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
theorem Setup.effect (b : Setup) (s : CPU) :
    Prepared b s (b.prepare s) := by
  cases b <;> constructor <;> simp (config := {decide := true})
    [Setup.prepare, Setup.code, saltCode, extractCode, labelCode, idsCode, expandCode,
      Setup.arguments, Setup.length, Setup.memory, Instruction.step, CPU.advance, CPU.put,
      CPU.reg, CPU.write, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Discv5.DeriveKeys.RISCV64
