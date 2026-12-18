import Proofs.Discv5DeriveKeysX86_64Footprint

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (move_effect localAccesses DataGrants DataPermitted execute_live_before)
open Crypto.P256.PointLoad.X86_64 (parentTrace local_observations scalar_access)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapper_form)

set_option maxHeartbeats 500000
set_option maxRecDepth 20000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

set_option linter.unusedSimpArgs false in
theorem args_accesses (s : Cpu) (live : s.ms = none) :
    accesses arguments s =
      [idle,
       idle,
       idle,
       idle,
       idle,
       word true (s.regs.get .rsp) 16,
       word true (s.regs.get .rsp) 0,
       word true (s.regs.get .rsp) 8,
       idle,
       idle,
       idle] := by
  simp only [arguments, accesses]
  rw [move_effect _ .rbx .rdi (by exact live)]
  rw [move_effect _ .rbp .rsi (by exact live)]
  rw [move_effect _ .r12 .rdx (by exact live)]
  rw [move_effect _ .r13 .rcx (by exact live)]
  rw [move_effect _ .r14 .r8 (by exact live)]
  rw [store_effect _ .rsp 16 33 9 (by exact live)]
  rw [store_effect _ .rsp 0 64 8 (by exact live)]
  simp (config := {decide := true}) [word, idle, storeImm, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.offset, Ea.addr, Cpu.getReg, Value.writeView_q, Value.writeView, Value.trunc,
    Size.mask, fromReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, Crypto.Poly1305.X86_64.move]

set_option linter.unusedSimpArgs false in
theorem salt_accesses (s : Cpu) (live : s.ms = none) :
    accesses saltCode s =
      [word true (s.regs.get .rsp) 80,
       word true (s.regs.get .rsp) 64,
       word true (s.regs.get .rsp) 72,
       idle,
       idle,
       idle] := by
  simp only [saltCode, accesses]
  rw [store_effect _ .rsp 80 63 9 (by exact live)]
  rw [store_effect _ .rsp 64 88 9 (by exact live)]
  simp (config := {decide := true}) [word, idle, storeImm, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.offset, Ea.addr, Cpu.getReg, Value.writeView_q, Value.writeView, Value.trunc,
    Size.mask, fromReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, Crypto.Poly1305.X86_64.move]

set_option linter.unusedSimpArgs false in
theorem extract_accesses (s : Cpu) (live : s.ms = none) :
    accesses extractCode s =
      [word true (s.regs.get .rsp) 152,
       word true (s.regs.get .rsp) 304,
       word true (s.regs.get .rsp) 288,
       word true (s.regs.get .rsp) 296,
       idle,
       idle,
       idle,
       idle] := by
  simp only [extractCode, accesses]
  rw [store_effect _ .rsp 152 136 12 (by exact live)]
  rw [store_effect _ .rsp 304 32 12 (by exact live)]
  rw [store_effect _ .rsp 288 56 12 (by exact live)]
  simp (config := {decide := true}) [word, idle, storeImm, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.offset, Ea.addr, Cpu.getReg, Value.writeView_q, Value.writeView, Value.trunc,
    Size.mask, fromReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, Crypto.Poly1305.X86_64.move]

set_option linter.unusedSimpArgs false in
theorem label_accesses (s : Cpu) (live : s.ms = none) :
    accesses labelCode s =
      [word true (s.regs.get .rsp) 360,
       word true (s.regs.get .rsp) 344,
       word true (s.regs.get .rsp) 352,
       idle,
       idle,
       idle] := by
  simp only [labelCode, accesses]
  rw [store_effect _ .rsp 360 90 12 (by exact live)]
  rw [store_effect _ .rsp 344 120 12 (by exact live)]
  simp (config := {decide := true}) [word, idle, storeImm, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.offset, Ea.addr, Cpu.getReg, Value.writeView_q, Value.writeView, Value.trunc,
    Size.mask, fromReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, Crypto.Poly1305.X86_64.move]

set_option linter.unusedSimpArgs false in
theorem ids_accesses (s : Cpu) (_live : s.ms = none) :
    accesses idsCode s =
      [idle,
       idle,
       idle] := by
  simp only [idsCode, accesses]
  simp (config := {decide := true}) [word, idle, storeImm, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.offset, Ea.addr, Cpu.getReg, Value.writeView_q, Value.writeView, Value.trunc,
    Size.mask, fromReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, Crypto.Poly1305.X86_64.move]

set_option linter.unusedSimpArgs false in
theorem expand_accesses (s : Cpu) (live : s.ms = none) :
    accesses expandCode s =
      [word true (s.regs.get .rsp) 464,
       word true (s.regs.get .rsp) 472,
       idle,
       word true (s.regs.get .rsp) 712,
       word true (s.regs.get .rsp) 696,
       word true (s.regs.get .rsp) 704,
       idle,
       idle,
       idle,
       idle,
       idle] := by
  simp only [expandCode, accesses]
  rw [store_effect _ .rsp 464 32 12 (by exact live)]
  rw [store_effect _ .rsp 472 224 12 (by exact live)]
  rw [step_lea .q .rax _ (by exact live) rfl]
  rw [store_effect _ .rax 16 0 8 (by exact live)]
  rw [store_effect _ .rax 0 56 7 (by exact live)]
  simp (config := {decide := true}) [word, idle, storeImm, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.offset, Ea.addr, Cpu.getReg, Value.writeView_q, Value.writeView, Value.trunc,
    Size.mask, fromReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, Crypto.Poly1305.X86_64.move]

set_option linter.unusedSimpArgs false in
private theorem pairs (i j n : Nat) (tail : List Instr) (next : Val → Val → List (Option (List DataAccess)))
    (more : ∀ t : Cpu, t.ms = none → accesses tail t = next (t.regs.get .rsp) (t.regs.get .r14))
    (s : Cpu) (live : s.ms = none) :
    accesses (⟨.mov .q (.reg .rax) (.mem (fromReg .rsp i)), 8⟩ ::
      ⟨.mov .q (.mem (fromReg .r14 j)) (.reg .rax), n⟩ :: tail) s =
      word false (s.regs.get .rsp) i :: word true (s.regs.get .r14) j ::
        next (s.regs.get .rsp) (s.regs.get .r14) := by
  rw [accesses, accesses, step_mov_reg_mem .q .rax (fromReg .rsp i) (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .r14 j) .rax (by exact live) rfl, more _ (by exact live)]
  simp (config := {decide := true}) [word, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Ea.offset, Ea.addr,
    fromReg, Regs.get_set_ne]

theorem publish_accesses (s : Cpu) (live : s.ms = none) :
    accesses publishCode s =
      [word false (s.regs.get .rsp) 720,
       word true (s.regs.get .r14) 0,
       word false (s.regs.get .rsp) 728,
       word true (s.regs.get .r14) 8,
       word false (s.regs.get .rsp) 736,
       word true (s.regs.get .r14) 16,
       word false (s.regs.get .rsp) 744,
       word true (s.regs.get .r14) 24,
       idle] := by
  unfold publishCode
  apply pairs 720 0 3 _ (fun sp dst => [word false sp 728, word true dst 8, word false sp 736, word true dst 16, word false sp 744, word true dst 24, idle]) _ _ live
  intro t1 ok1
  apply pairs 728 8 4 _ (fun sp dst => [word false sp 736, word true dst 16, word false sp 744, word true dst 24, idle]) _ _ ok1
  intro t2 ok2
  apply pairs 736 16 4 _ (fun sp dst => [word false sp 744, word true dst 24, idle]) _ _ ok2
  intro t3 ok3
  apply pairs 744 24 4 _ (fun sp dst => [idle]) _ _ ok3
  intro t4 ok4
  rfl

end Discv5.DeriveKeys.X86_64
