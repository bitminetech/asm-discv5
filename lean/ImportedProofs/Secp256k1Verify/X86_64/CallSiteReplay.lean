import ImportedProofs.Secp256k1Verify.X86_64.CallSites
import ImportedProofs.Secp256k1Verify.X86_64.Admission

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def Site.preparedState (site : Site) (u : Cpu) := execute site.arguments u
def Site.calledState (site : Site) (u : Cpu) := step site.branch (site.preparedState u)
def Site.trace (site : Site) (u : Cpu) : List Event :=
  let t := site.preparedState u
  parentTrace site.arguments u ++ [(t.rip, site.branch, [⟨true, t.regs.get .rsp - 8#64, 8⟩])]

theorem Site.prepare_data (site : Site) (a : Authority) (u : Cpu) : DataGrants a site.arguments u := by
  cases site <;> first
    | exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    | exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    | exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem Entry.linked_child_entry {s u : Cpu} {a : Authority} (h : Entry s a) (site : Site)
    (pc : u.rip = s.rip + BitVec.ofNat 64 site.argumentOffset) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (site.trace u) (site.calledState u) ∧
      Prepared site s.rip u (site.preparedState u) ∧
      (site.calledState u).rip = s.rip + BitVec.ofNat 64 site.child.entryOffset ∧
      (site.calledState u).regs = (site.preparedState u).regs.set .rsp (u.regs.get .rsp - 8#64) ∧
      (site.calledState u).mem = u.mem.writeSize .q (u.regs.get .rsp - 8#64)
        (s.rip + BitVec.ofNat 64 (site.offset + 5)) ∧ (site.calledState u).ms = none := by
  let t := site.preparedState u
  have prepared : Prepared site s.rip u t := site.prepare s.rip u pc live
  have code := h.executable .verify
  have begin := path_replay site.checked.1 pc text ⟨code.code, code.separate⟩ (site.prepare_data a u) prepared.live
  have near := h.near site.child.entryOffset (by cases site <;> decide)
  have branch := site.branch_effect prepared near
  have shape : (family s.rip).form .verify site.branch := by unfold Site.branch; exact .call _
  have found := fetch_loaded (begin.keeps_code code text) prepared.pc
    (by cases site <;> decide : site.offset < 2^64) site.checked.2
  have seen : (family s.rip).observes .verify t site.branch =
      some [⟨true, t.regs.get .rsp - 8#64, 8⟩] := by rfl
  have safe : PermittedAccesses a t site.branch [⟨true, t.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, fits, rfl⟩
      change j < 5 at fits
      rw [prepared.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply code.code
      change site.offset + j < 0x46d
      cases site <;> (simp only [Site.offset]; omega)
    · intro access selected p hp
      rcases List.mem_singleton.mp selected with rfl
      have position : t.regs.get .rsp - 8#64 = s.regs.get .rsp - 896#64 := by
        rw [prepared.stack, sp, BitVec.sub_sub]
        rfl
      exact h.child_slot p (by simpa only [position] using hp)
  exact ⟨begin.append (wrapper_step prepared.live found shape seen safe), prepared, branch⟩

end Discv5.Imported.Secp256k1Verify.X86_64
