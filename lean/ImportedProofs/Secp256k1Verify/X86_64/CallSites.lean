import ImportedProofs.Secp256k1Verify.X86_64.Replay
import Proofs.Poly1305.X86MacFragments

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

inductive Child
  | mul | power | scalar | add | affine
deriving DecidableEq, Repr

def Child.entryOffset : Child → Nat
  | .mul => 0x1330
  | .power => 0x1250
  | .scalar => pointMulOffset
  | .add => pointAddOffset
  | .affine => affineOffset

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
  | .encodeS => 0x292
  | .inverse => 0x2b1
  | .encodeHash => 0x2d1
  | .scaleHash => 0x2f1
  | .decodeU1 => 0x311
  | .encodeR => 0x331
  | .scaleR => 0x351
  | .decodeU2 => 0x371
  | .generatorProduct => 0x38b
  | .keyProduct => 0x3a4
  | .sum => 0x3c1
  | .normalize => 0x3d6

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

private def stackAddress (dst : GPR) (off : Nat) (width : Nat := 8) : Instr :=
  ⟨.lea .q dst {base := some .rsp, disp := BitVec.ofNat 64 off}, width⟩

private def powerAddress : Instr := ⟨.lea .q .rdx {ripRel := true, disp := 0x16aa}, 7⟩

private theorem stack_address_effect (s : Cpu) (dst : GPR) (off width : Nat) (live : s.ms = none) :
    step (stackAddress dst off width) s = {s with
      regs := s.regs.set dst (s.regs.get .rsp + BitVec.ofNat 64 off),
      rip := s.rip + BitVec.ofNat 64 width} := by
  rw [stackAddress, step_lea .q dst _ live rfl]
  simp [Ea.offset, Value.writeView_q]

private theorem power_address_effect (s : Cpu) (live : s.ms = none) :
    step powerAddress s = {s with
      regs := s.regs.set .rdx (s.rip + 7#64 + 0x16aa#64), rip := s.rip + 7#64} := by
  rw [powerAddress, step_lea .q .rdx _ live rfl]
  simp [Ea.offset, Value.writeView_q]

def Site.arguments (site : Site) : List Instr :=
  [stackAddress .rdi site.destination, stackAddress .rsi site.operand] ++
    match site.child with
    | .mul => [stackAddress .rdx site.other, move .rcx .r15]
    | .power => [powerAddress, move .rcx .r15]
    | .scalar => [stackAddress .rdx site.other (if site = .keyProduct then 4 else 5)]
    | .add => [stackAddress .rdx site.other]
    | .affine => []

def Site.argumentWidth (site : Site) : Nat :=
  match site.child with
  | .mul => 27
  | .power => 26
  | .scalar => if site = .keyProduct then 20 else 21
  | .add => 24
  | .affine => 16

def Site.argumentOffset (site : Site) : Nat := site.offset - site.argumentWidth
def Site.branch (site : Site) : Instr :=
  ⟨.call (.rel (BitVec.ofNat 64 (site.child.entryOffset - (site.offset + 5)))), 5⟩

theorem Site.checked (site : Site) :
    checkPath site.argumentOffset site.arguments = true ∧ decodeAt site.offset = some site.branch := by
  cases site <;> decide +kernel

structure Prepared (site : Site) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 site.offset
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  destination : t.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 site.destination
  first : t.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 site.operand
  second : t.regs.get .rdx = match site.child with
    | .power => base + BitVec.ofNat 64 inverseExponentOffset
    | .affine => s.regs.get .rdx
    | _ => s.regs.get .rsp + BitVec.ofNat 64 site.other
  modulus : t.regs.get .rcx = match site.child with
    | .mul | .power => s.regs.get .r15
    | _ => s.regs.get .rcx
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

set_option linter.unusedSimpArgs false in
theorem Site.prepare (site : Site) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.argumentOffset) (live : s.ms = none) :
    Prepared site base s (execute site.arguments s) := by
  cases site <;> constructor
  all_goals try intro r a b c d
  all_goals simp (config := {decide := true}) [Site.arguments, Site.offset, Site.argumentOffset,
    Site.argumentWidth, Site.child, Child.entryOffset, pointMulOffset, pointAddOffset, affineOffset,
    inverseExponentOffset, Site.destination, Site.operand, Site.other, execute,
    stack_address_effect, power_address_effect, move_effect, live,
    Regs.get_set_same, Regs.get_set_ne, pc, BitVec.add_assoc, *]
  all_goals simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

theorem Site.branch_effect {site : Site} {base : Val} {s t : Cpu} (prepared : Prepared site base s t)
    (target : canonical (base + BitVec.ofNat 64 site.child.entryOffset) = true) :
    let out := step site.branch t
    out.rip = base + BitVec.ofNat 64 site.child.entryOffset ∧
      out.regs = t.regs.set .rsp (s.regs.get .rsp - 8#64) ∧
      out.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.offset + 5)) ∧
      out.ms = none := by
  have address : t.rip + 5#64 + BitVec.ofNat 64 (site.child.entryOffset - (site.offset + 5)) =
      base + BitVec.ofNat 64 site.child.entryOffset := by
    rw [prepared.pc]
    cases site <;> simp [Site.child, Site.offset, Child.entryOffset, pointMulOffset, pointAddOffset,
      affineOffset, BitVec.add_assoc]
  rw [Site.branch, step_call_rel _ prepared.live (address.symm ▸ target)]
  refine ⟨address, ?_, ?_, prepared.live⟩
  · rw [prepared.stack]
    rfl
  · simp [prepared.stack, prepared.memory, prepared.pc, BitVec.ofNat_add, BitVec.add_assoc]

end Discv5.Imported.Secp256k1Verify.X86_64
