import ImportedProofs.Discv5ReseedRISCV64.LinuxView
import Models.RISCV64SailDecodeProof

namespace Discv5.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort

structure UserDecodeProfile (s : RegisterMachine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d
  user : s.regs.get? .cur_privilege = some .User
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

private theorem run_currentlyEnabled_pause (s : RegisterMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem run_decode_register (word : BitVec 5) (s : RegisterMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem run_decode_mul_op (word : BitVec 3) (s : RegisterMachine) :
    (encdec_mul_op_backwards word).run s =
      if word = 0#3 then .ok ⟨.Low, .Signed, .Signed⟩ s
      else if word = 1#3 then .ok ⟨.High, .Signed, .Signed⟩ s
      else if word = 2#3 then .ok ⟨.High, .Signed, .Unsigned⟩ s
      else if word = 3#3 then .ok ⟨.High, .Unsigned, .Unsigned⟩ s
      else .error (.Assertion "Pattern match failure at unknown location") s := by
  obtain ⟨⟨n, hn⟩⟩ := word
  interval_cases n <;> rfl

/-- Check one generated certificate against the original decoder and the image's
reference instruction. The kernel infers the AST from the decoder reduction. -/
macro "reseed_sail_decode16 " word:term:max " in " s:term:max &" under " profile:term:max
    " as " project:term:max &" agrees " legacy:term : tactic =>
  `(tactic|
    (change ∃ (bytes : Nat) (ast : LeanRV64D.instruction) (op : _),
      some (2, (encdec_compressed_backwards $word).run $s) =
        some (bytes, .ok ast $s) ∧
      $project (bytes, ast) = some op ∧ $legacy = some op
     unfold encdec_compressed_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_decode_register,
       run_currentlyEnabled_zca $s ($profile).misa, if_false, if_true]
     refine ⟨_, _, _, rfl, rfl, ?_⟩
     decide +kernel))

/-- Check a base-width linked instruction under the same runtime CSR profile. -/
macro "reseed_sail_decode32 " word:term:max " in " s:term:max &" under " profile:term:max
    " as " project:term:max &" agrees " legacy:term : tactic =>
  `(tactic|
    (change ∃ (bytes : Nat) (ast : LeanRV64D.instruction) (op : _),
      some (4, (encdec_backwards $word).run $s) =
        some (bytes, .ok ast $s) ∧
      $project (bytes, ast) = some op ∧ $legacy = some op
     unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_decode_register,
       run_decode_mul_op,
       run_currentlyEnabled_pause, ($profile).landing,
       run_currentlyEnabled_mul $s ($profile).misa, run_currentlyEnabled_zmmul $s ($profile).misa,
       if_false, if_true]
     refine ⟨_, _, _, rfl, rfl, ?_⟩
     decide +kernel))

end Discv5.Reseed.RISCV64
