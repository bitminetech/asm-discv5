import ImportedProofs.Secp256k1Verify.X86_64.RZeroPath
import ImportedProofs.Secp256k1Verify.X86_64.RangeGrants

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append)
open Crypto.P256.PointLoad.X86_64 (parentTrace compareModulus compare_effect modulusWordsAt)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def rBoundGate : List Instr := compareModulus ++ [branchCarry false 0x3ca#64]

structure RBoundChecked (s u v : Cpu) : Prop where
  pc : v.rip = s.rip + (if (words u).value < (modulusWordsAt u).value then 0x89#64 else 0x453#64)
  live : v.ms = none
  registers : ∀ r, r ≠ .rax → v.regs.get r = u.regs.get r
  memory : v.mem = u.mem

theorem Entry.check_r_bound {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0x68#64) (live : u.ms = none)
    (ptr : u.regs.get .r15 = s.rip + 0x1830#64) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (parentTrace rBoundGate u) (execute rBoundGate u) ∧
      RBoundChecked s u (execute rBoundGate u) := by
  let tested := execute compareModulus u
  have test := compare_effect u live
  have accept := compare_r_accept u live
  have target : tested.rip + 6#64 + 0x3ca#64 = s.rip + 0x453#64 := by
    rw [test.pc, pc]
    bv_omega
  have branch := branch_carry_effect tested false 0x3ca#64 test.live (by rw [target]; exact h.near 0x453 (by decide))
  have run : execute rBoundGate u = step (branchCarry false 0x3ca#64) tested := by
    simp [rBoundGate, execute, List.foldl_append, tested]
  have result : RBoundChecked s u (execute rBoundGate u) := by
    rw [run, branch]
    refine ⟨?_, test.live, test.saved, test.memory⟩
    rw [test.pc, pc]
    by_cases small : (words u).value < (modulusWordsAt u).value
    · have carry : tested.flags.cf = true := accept.mpr small
      simp [small, carry, BitVec.add_assoc]
    · have carry : tested.flags.cf = false := Bool.eq_false_iff.mpr (fun yes => small (accept.mp yes))
      simp [small, carry, BitVec.add_assoc]
  have readData : DataGrants a compareModulus u := by
    apply order_data live
    intro access member p byte
    simp only [boundReads, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨off, hOff, rfl⟩ := member
    rw [ptr] at byte
    rcases hOff with eq | eq | eq | eq <;> subst off
    · exact checked_access false h.image.extent h.image.read 0x1830 8
        (by change 0x1830 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1838 8
        (by change 0x1838 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1840 8
        (by change 0x1840 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1848 8
        (by change 0x1848 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
  have allData : DataGrants a rBoundGate u := (data_grants_append _ _ _ _).mpr
    ⟨readData, ⟨[], rfl, by simp⟩, trivial⟩
  let code := h.executable .verify
  exact ⟨path_replay compare_r_site pc text ⟨code.code, code.separate⟩ allData result.live, result⟩

end Discv5.Imported.Secp256k1Verify.X86_64
