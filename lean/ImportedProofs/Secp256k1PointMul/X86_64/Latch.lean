import ImportedProofs.Secp256k1PointMul.X86_64.Control

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

private theorem outer_condition (i : Fin 256) (flags : Flags) :
    Cc.ns.eval (Flags.dec .q (BitVec.ofNat 64 i.val) flags) = decide (0 < i.val) := by
  have fixed : ∀ i : Fin 256,
      Cc.ns.eval (Flags.dec .q (BitVec.ofNat 64 i.val) (default : Flags)) =
        decide (0 < i.val) := by decide +kernel
  exact fixed i

theorem round_latch_effect {base : Val} {s : Cpu} (index : Fin 256)
    (live : s.ms = none) (pc : s.rip = base + 0x175#64)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 index.val)
    (target : canonical (base + 0x11e#64) = true) :
    let out := execute roundLatchCode s
    out.rip = base + (if 0 < index.val then 0x11e else 0x17a) ∧
      out.regs.get .r12 = s.regs.get .r12 - 1#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
      (∀ r, r ≠ .r12 → out.regs.get r = s.regs.get r) := by
  let before := step decrement s
  have dec : before =
      { s with
        regs := s.regs.set .r12 (s.regs.get .r12 - 1#64)
        flags := Flags.dec .q (s.regs.get .r12) s.flags
        rip := s.rip + 3#64 } := by
    unfold before decrement
    rw [step_dec_reg _ _ live]
    have full (w : Val) : w &&& 0xffffffffffffffff#64 = w := BitVec.and_allOnes
    simp [Cpu.getReg, Value.trunc, Value.writeView, Size.mask, Flags.subResult, full]
  have beforeLive : before.ms = none := dec ▸ live
  have branchTarget : before.rip + 2#64 + (-92#64) = base + 0x11e#64 := by
    rw [dec]
    simp only [pc, BitVec.add_assoc]
    rfl
  have fall : before.rip + 2#64 = base + 0x17a#64 := by
    rw [dec]
    simp only [pc, BitVec.add_assoc]
    rfl
  have choose : Cc.ns.eval before.flags = decide (0 < index.val) := by
    rw [dec]
    change Cc.ns.eval (Flags.dec .q (s.regs.get .r12) s.flags) = _
    rw [counter]
    exact outer_condition index s.flags
  rw [show execute roundLatchCode s = step ⟨.jcc .ns (-92#64), 2⟩ before by rfl]
  rw [step_jcc _ _ beforeLive (fun _ => by rw [branchTarget]; exact target), choose, branchTarget, fall, dec]
  by_cases more : 0 < index.val <;>
    simp (config := {decide := true}) [more, live] <;>
    intro r neq <;> exact Regs.get_set_ne _ _ _ _ (fun equal => neq equal.symm)

end Discv5.Imported.Secp256k1PointMul.X86_64
