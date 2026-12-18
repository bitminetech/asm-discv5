import Proofs.Discv5DeriveKeysRISCV64Calls

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission dataTrace
  step_keeps_permissions step_preserves_permission fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}

open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Discv5.Reseed.RISCV64 (store_preserves_executable)

structure Installed (layout : LinkLayout) (base : Addr) (m : Memory) : Prop where
  even : ∀ site ∈ sites layout, (base + BitVec.ofNat 64 site.offset).toNat % 2 = 0
  execute : ∀ site ∈ sites layout, m.canExec (base + BitVec.ofNat 64 site.offset) 4 = true
  loaded : ∀ site ∈ sites layout,
    instructionBits m (base + BitVec.ofNat 64 site.offset) = site.encoding.fetchResult

theorem exec_four (m : Memory) (p : Addr) (h : m.canExec p 4 = true) :
    (m.perm p).x = true ∧ (m.perm (p + 1#64)).x = true ∧
      (m.perm (p + 2#64)).x = true ∧ (m.perm (p + 3#64)).x = true := by
  simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_eq_true, and_true,
    BitVec.add_assoc, BitVec.reduceAdd] using h

theorem Installed.keep {m n : Memory} (text : Installed layout base m)
    (perm : ∀ p, n.perm p = m.perm p)
    (same : ∀ p, (m.perm p).x = true → n.read8 p = m.read8 p) :
    Installed layout base n := by
  refine ⟨text.even, fun i hit => (allPerm_eq_of_perm perm (·.x) _ _).trans (text.execute i hit), ?_⟩
  intro i hit
  obtain ⟨b0, b1, b2, b3⟩ := exec_four _ _ (text.execute i hit)
  rw [← text.loaded i hit]
  simp only [instructionBits, Arm64.Memory.read16, Arm64.Memory.read32, BitVec.add_zero,
    same _ b0, same _ b1, same _ b2, same _ b3]

private theorem executable_byte_after_instruction (i : Instruction) (s : CPU) (a : Addr)
    (exec : (s.mem.perm a).x = true)
    (allowed : ∀ access ∈ i.op.accesses s, access.permitted s.mem = true) :
    (i.step s).mem.read8 a = s.mem.read8 a := by
  rcases i with ⟨op, width⟩
  cases op
  case store w src reg offset =>
    have grant := allowed (.write (s.reg reg + offset) w) (by simp [Op.accesses])
    simp only [Access.permitted, Bool.and_eq_true] at grant
    exact store_preserves_executable exec grant.2 (s.reg src)
  case branch => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

theorem Installed.after (text : Installed layout base s.mem) (i : Instruction)
    (allowed : ∀ access ∈ i.op.accesses s, access.permitted s.mem = true) :
    Installed layout base (i.step s).mem :=
  text.keep (fun p => (step_keeps_permissions i s p).symm)
    (fun p h => executable_byte_after_instruction i s p h allowed)

theorem Installed.atSite (text : Installed layout base s.mem) {site : Site}
    (inside : site ∈ sites layout) (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    s.pc.toNat % 2 = 0 ∧ WrapperFetchPermission s ∧
      instructionBits s.mem s.pc = site.encoding.fetchResult := by
  have exec := text.execute site inside
  have loaded := text.loaded site inside
  have even := text.even site inside
  rw [← pc] at exec loaded even
  obtain ⟨a, b, c, d⟩ := exec_four _ _ exec
  refine ⟨even, ⟨fun _ => exec, ?_, ?_⟩, loaded⟩
  · intro _
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, a, b, Bool.and_self]
  · intro _ _
    change s.mem.canExec (s.pc + 2#64) 2 = true
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, c, BitVec.add_assoc, BitVec.reduceAdd,
      d, Bool.and_self]

end Discv5.DeriveKeys.RISCV64
