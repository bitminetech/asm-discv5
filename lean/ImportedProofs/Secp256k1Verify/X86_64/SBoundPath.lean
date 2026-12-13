import ImportedProofs.Secp256k1Verify.X86_64.SZeroPath
import ImportedProofs.Secp256k1Verify.X86_64.SignatureGate
import ImportedProofs.Secp256k1Verify.X86_64.RangeGrants

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def sBoundGate : List Instr := compareSBound ++ [branchCarry true 0x354#64]

structure SBoundChecked (s u v : Cpu) : Prop where
  pc : v.rip = s.rip + (if (halfOrderWordsAt u).value < (words u).value then 0x453#64 else 0xff#64)
  live : v.ms = none
  registers : ∀ r, r ≠ .rax → v.regs.get r = u.regs.get r
  memory : v.mem = u.mem

theorem Entry.check_s_bound {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0xde#64) (live : u.ms = none)
    (ptr : u.regs.get .rdx = s.rip + 0x1978#64) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (parentTrace sBoundGate u) (execute sBoundGate u) ∧
      SBoundChecked s u (execute sBoundGate u) := by
  let tested := execute compareSBound u
  have test := compare_half_effect u live
  have accept := compare_half_reject u live
  have target : tested.rip + 6#64 + 0x354#64 = s.rip + 0x453#64 := by
    rw [test.pc, pc]
    bv_omega
  have branch := branch_carry_effect tested true 0x354#64 test.live (by rw [target]; exact h.near 0x453 (by decide))
  have run : execute sBoundGate u = step (branchCarry true 0x354#64) tested := by
    simp [sBoundGate, execute, List.foldl_append, tested]
  have result : SBoundChecked s u (execute sBoundGate u) := by
    rw [run, branch]
    refine ⟨?_, test.live, test.saved, test.memory⟩
    rw [test.pc, pc]
    by_cases small : (halfOrderWordsAt u).value < (words u).value
    · have carry : tested.flags.cf = true := accept.mpr small
      simp [small, carry, BitVec.add_assoc]
    · have carry : tested.flags.cf = false := Bool.eq_false_iff.mpr (fun yes => small (accept.mp yes))
      simp [small, carry, BitVec.add_assoc]
  have readData : DataGrants a compareSBound u := by
    apply half_order_data live
    intro access member p byte
    simp only [boundReads, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨off, hOff, rfl⟩ := member
    rw [ptr] at byte
    rcases hOff with eq | eq | eq | eq <;> subst off
    · exact checked_access false h.image.extent h.image.read 0x1978 8
        (by change 0x1978 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1980 8
        (by change 0x1980 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1988 8
        (by change 0x1988 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
    · exact checked_access false h.image.extent h.image.read 0x1990 8
        (by change 0x1990 + 8 ≤ 0x1998; decide) p (by simpa [linked, BitVec.add_assoc] using byte)
  have allData : DataGrants a sBoundGate u := (data_grants_append _ _ _ _).mpr
    ⟨readData, ⟨[], rfl, by simp⟩, trivial⟩
  let code := h.executable .verify
  exact ⟨path_replay compare_s_site pc text ⟨code.code, code.separate⟩ allData result.live, result⟩

theorem Entry.half_order_pointer {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0xd7#64) (live : u.ms = none) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (parentTrace [halfOrderAddress] u) (step halfOrderAddress u) ∧
      (step halfOrderAddress u).rip = s.rip + 0xde#64 ∧
      (step halfOrderAddress u).ms = none ∧
      (step halfOrderAddress u).regs.get .rdx = s.rip + 0x1978#64 ∧
      (∀ r, r ≠ .rdx → (step halfOrderAddress u).regs.get r = u.regs.get r) ∧
      (step halfOrderAddress u).mem = u.mem := by
  have eff := half_order_effect u live
  let code := h.executable .verify
  have data : DataGrants a [halfOrderAddress] u := ⟨⟨[], rfl, by simp⟩, trivial⟩
  have live' : (step halfOrderAddress u).ms = none := by rw [eff]; exact live
  refine ⟨path_replay half_order_site pc text ⟨code.code, code.separate⟩ data live', ?_, live', ?_, ?_, ?_⟩
  · rw [eff, pc]
    simp only [BitVec.add_assoc]
    rfl
  · rw [eff]
    change (u.regs.set .rdx _).get .rdx = _
    rw [Regs.get_set_same, pc]
    simp only [BitVec.add_assoc]
    rfl
  · intro r away
    rw [eff]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm away)
  · rw [eff]

end Discv5.Imported.Secp256k1Verify.X86_64
