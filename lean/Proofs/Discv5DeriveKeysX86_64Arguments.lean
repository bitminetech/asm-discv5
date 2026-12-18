import Proofs.Discv5DeriveKeysX86_64Blocks

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def Setup.prepare (b : Setup) (s : Cpu) : Cpu := execute b.code s

def Setup.arguments (s : Cpu) : Setup → BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  | .salt => (s.regs.get .rsp + 88#64, s.regs.get .r12, 63, s.regs.get .rcx, s.regs.get .r8)
  | .extract => (s.regs.get .rsp + 64#64, s.regs.get .rsp, s.regs.get .rsp + 152#64, s.regs.get .rsp + 312#64, s.regs.get .r8)
  | .label => (s.regs.get .rsp + 368#64, s.rip - 278#64, 26, s.regs.get .rcx, s.regs.get .r8)
  | .ids => (s.regs.get .rax, s.regs.get .r13, 64, s.regs.get .rcx, s.regs.get .r8)
  | .expand => (s.regs.get .rsp + 288#64, s.regs.get .rsp + 344#64, s.regs.get .rsp + 464#64, s.regs.get .rsp + 472#64, s.regs.get .rsp + 696#64)

def Setup.memory (s : Cpu) (b : Setup) :=
  match b with
  | .salt =>
    let m := s.mem.writeSize .q (s.regs.get .rsp + 80#64) 63
    let m := m.writeSize .q (s.regs.get .rsp + 64#64) 88
    let m := m.writeSize .q (s.regs.get .rsp + 72#64) 24
    m
  | .extract =>
    let m := s.mem.writeSize .q (s.regs.get .rsp + 152#64) 136
    let m := m.writeSize .q (s.regs.get .rsp + 304#64) 32
    let m := m.writeSize .q (s.regs.get .rsp + 288#64) 56
    let m := m.writeSize .q (s.regs.get .rsp + 296#64) 24
    m
  | .label =>
    let m := s.mem.writeSize .q (s.regs.get .rsp + 360#64) 90
    let m := m.writeSize .q (s.regs.get .rsp + 344#64) 120
    let m := m.writeSize .q (s.regs.get .rsp + 352#64) 24
    m
  | .ids => s.mem
  | .expand =>
    let m := s.mem.writeSize .q (s.regs.get .rsp + 464#64) 32
    let m := m.writeSize .q (s.regs.get .rsp + 472#64) 224
    let m := m.writeSize .q (s.regs.get .rsp + 712#64) 0
    let m := m.writeSize .q (s.regs.get .rsp + 696#64) 56
    let m := m.writeSize .q (s.regs.get .rsp + 704#64) 24
    m

def Setup.length : Setup → Nat
  | .salt => 40
  | .extract => 73
  | .label => 56
  | .ids => 11
  | .expand => 95

structure Prepared (b : Setup) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 b.length
  stack : t.regs.get .rsp = s.regs.get .rsp
  args : (t.regs.get .rdi, t.regs.get .rsi, t.regs.get .rdx, t.regs.get .rcx, t.regs.get .r8) = b.arguments s
  held : (t.regs.get .rbx, t.regs.get .rbp, t.regs.get .r12, t.regs.get .r13, t.regs.get .r14) =
    (s.regs.get .rbx, s.regs.get .rbp, s.regs.get .r12, s.regs.get .r13, s.regs.get .r14)
  memory : t.mem = b.memory s
  live : t.ms = none

theorem Setup.length_eq (b : Setup) : b.offset + b.length = b.edge.offset := by
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
theorem Setup.effect (b : Setup) (s : Cpu) (live : s.ms = none) :
    Prepared b s (b.prepare s) := by
  cases b with
  | salt =>
    unfold Setup.prepare
    simp only [Setup.code, saltCode, execute, List.foldl_cons, List.foldl_nil]
    rw [store_effect _ .rsp 80 63 9 (by exact live)]
    rw [store_effect _ .rsp 64 88 9 (by exact live)]
    rw [store_effect _ .rsp 72 24 9 (by exact live)]
    rw [step_lea .q .rdi _ (by exact live) rfl]
    rw [move_effect _ .rsi .r12 (by exact live)]
    rw [step_mov_reg_imm .d .rdx 63 (by exact live)]
    constructor <;> simp (config := {decide := true})
      [Setup.memory, Setup.arguments, Setup.length, live, Ea.offset, Value.writeView_q, Value.writeView,
        Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  | extract =>
    unfold Setup.prepare
    simp only [Setup.code, extractCode, execute, List.foldl_cons, List.foldl_nil]
    rw [store_effect _ .rsp 152 136 12 (by exact live)]
    rw [store_effect _ .rsp 304 32 12 (by exact live)]
    rw [store_effect _ .rsp 288 56 12 (by exact live)]
    rw [store_effect _ .rsp 296 24 12 (by exact live)]
    rw [step_lea .q .rdi _ (by exact live) rfl]
    rw [step_lea .q .rsi _ (by exact live) rfl]
    rw [step_lea .q .rdx _ (by exact live) rfl]
    rw [step_lea .q .rcx _ (by exact live) rfl]
    constructor <;> simp (config := {decide := true})
      [Setup.memory, Setup.arguments, Setup.length, live, Ea.offset, Value.writeView_q, Value.writeView,
        Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  | label =>
    unfold Setup.prepare
    simp only [Setup.code, labelCode, execute, List.foldl_cons, List.foldl_nil]
    rw [store_effect _ .rsp 360 90 12 (by exact live)]
    rw [store_effect _ .rsp 344 120 12 (by exact live)]
    rw [store_effect _ .rsp 352 24 12 (by exact live)]
    rw [step_lea .q .rdi _ (by exact live) rfl]
    rw [step_lea .q .rsi _ (by exact live) rfl]
    rw [step_mov_reg_imm .d .rdx 26 (by exact live)]
    constructor <;> simp (config := {decide := true})
      [Setup.memory, Setup.arguments, Setup.length, live, Ea.offset, Value.writeView_q, Value.writeView,
        Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  | ids =>
    unfold Setup.prepare
    simp only [Setup.code, idsCode, execute, List.foldl_cons, List.foldl_nil]
    rw [move_effect _ .rdi .rax (by exact live)]
    rw [move_effect _ .rsi .r13 (by exact live)]
    rw [step_mov_reg_imm .d .rdx 64 (by exact live)]
    constructor <;> simp (config := {decide := true})
      [Setup.memory, Setup.arguments, Setup.length, live, Ea.offset, Value.writeView_q, Value.writeView,
        Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  | expand =>
    unfold Setup.prepare
    simp only [Setup.code, expandCode, execute, List.foldl_cons, List.foldl_nil]
    rw [store_effect _ .rsp 464 32 12 (by exact live)]
    rw [store_effect _ .rsp 472 224 12 (by exact live)]
    rw [step_lea .q .rax _ (by exact live) rfl]
    rw [store_effect _ .rax 16 0 8 (by exact live)]
    rw [store_effect _ .rax 0 56 7 (by exact live)]
    rw [store_effect _ .rax 8 24 8 (by exact live)]
    rw [step_lea .q .rdi _ (by exact live) rfl]
    rw [step_lea .q .rsi _ (by exact live) rfl]
    rw [step_lea .q .rdx _ (by exact live) rfl]
    rw [step_lea .q .rcx _ (by exact live) rfl]
    rw [step_lea .q .r8 _ (by exact live) rfl]
    constructor <;> simp (config := {decide := true})
      [Setup.memory, Setup.arguments, Setup.length, live, Ea.offset, Value.writeView_q, Value.writeView,
        Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl

end Discv5.DeriveKeys.X86_64
