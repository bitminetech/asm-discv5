import ImportedProofs.Secp256k1Verify.X86_64.LoadR
import ImportedProofs.Secp256k1Verify.X86_64.ZeroScalar

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def rZeroGate : List Instr := testScalar ++ [branchZero 0x3eb#64]

structure CheckedR (s u v : Cpu) : Prop where
  pc : v.rip = s.rip + (if (words u).value = 0 then 0x453#64 else 0x68#64)
  live : v.ms = none
  registers : ∀ r, r ≠ .rcx → v.regs.get r = u.regs.get r
  memory : v.mem = u.mem

theorem Entry.check_zero_r {s t u : Cpu} {a : Authority} (h : Entry s a)
    (input : LoadedR s t u) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (parentTrace rZeroGate u) (execute rZeroGate u) ∧
      CheckedR s u (execute rZeroGate u) := by
  let tested := execute testScalar u
  have test := test_scalar u input.live
  have live : tested.ms = none := test.live.trans input.live
  have target : tested.rip + 6#64 + 0x3eb#64 = s.rip + 0x453#64 := by
    rw [test.pc, input.pc]
    bv_omega
  have branch := branch_zero_effect tested 0x3eb#64 live (by rw [target]; exact h.near 0x453 (by decide))
  have run : execute rZeroGate u = step (branchZero 0x3eb#64) tested := by
    simp [rZeroGate, execute, List.foldl_append, tested]
  have result : CheckedR s u (execute rZeroGate u) := by
    rw [run, branch]
    refine ⟨?_, live, test.registers, test.memory⟩
    rw [test.flag, test.pc, input.pc]
    by_cases zero : (words u).value = 0 <;> simp [zero, BitVec.add_assoc]
  have data : DataGrants a rZeroGate u :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
      ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  let code := h.executable .verify
  exact ⟨path_replay zero_r_site input.pc text ⟨code.code, code.separate⟩ data result.live, result⟩

end Discv5.Imported.Secp256k1Verify.X86_64
