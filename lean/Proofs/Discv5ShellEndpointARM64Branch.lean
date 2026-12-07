import Proofs.Discv5ShellEndpointARM64Prepare

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)

def compare32 (s : State) (x y : BitVec 32) (pc : Address) : State :=
  (s.setPState (AddWithCarry32 x (~~~y) true).2).setPC pc

theorem eval_bne32 (profile : Profile) (base : Address) (s : State) (x y : BitVec 32) (pc delta : Address) :
    (program profile base).evalInst (.bCond .NE delta) (compare32 s x y pc) =
      compare32 s x y (if x = y then pc + 4#64 else pc + delta) := by
  change (if !(AddWithCarry32 x (~~~y) true).2.z then _ else _) = _
  rw [Discv5.IPLAN.ARM64.cmp32_eq]
  by_cases eq : x = y <;> simp [eq, compare32, State.setPC, State.advancePC]

/-- A comparison followed by its neighboring B.NE. Displacements in this
symbol are forward and measured in instruction words from the B.NE itself. -/
private theorem branch_after_compare {profile : Profile} {initial s : State} {site taken : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (x y : BitVec 32) (bound : site + 1 < 34)
    (relative : site + 1 ≤ taken)
    (cmpStep : (program profile initial.pc).evalInst (instructions profile)[site]! s =
      compare32 s x y (sitePC initial.pc (site + 1)))
    (plainCmp : observe (instructions profile)[site]! s = plain initial site)
    (branchAt : (instructions profile)[site+1]! = .bCond .NE (BitVec.ofNat 64 (4 * (taken - (site+1))))) :
    let target := if x = y then site+2 else taken
    let after := compare32 s x y (sitePC initial.pc target)
    Cursor profile initial target after ∧
      Segment profile initial.pc (continuation initial) s [plain initial site, plain initial (site+1)] after := by
  dsimp only
  let compared := compare32 s x y (sitePC initial.pc (site+1))
  have comparedAt : compared.pc = sitePC initial.pc (site+1) := rfl
  have second : (program profile initial.pc).evalInst (instructions profile)[site+1]! compared =
      compare32 s x y
        (sitePC initial.pc (if x = y then site + 2 else taken)) := by
    rw [branchAt]
    change (program profile initial.pc).evalInst (.bCond .NE _) (compare32 s _ _ _) = _
    rw [eval_bne32]
    by_cases eq : x = y
    · simp only [eq, if_pos, compare32, site_advance]
    · simp only [eq, if_false, compare32]
      have targetPC : sitePC initial.pc (site+1) + BitVec.ofNat 64 (4 * (taken - (site+1))) =
          sitePC initial.pc taken := by
        unfold sitePC
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [targetPC]
  have firstStep := retire entry ⟨site, by omega⟩ cursor.atSite cursor.live cursor.frame cmpStep
  have secondStep := retire (current := compared) entry ⟨site+1, bound⟩ comparedAt cursor.live cursor.frame second
  have secondEvent : observe (instructions profile)[site+1]! compared = plain initial (site+1) := by
    rw [branchAt]
    rfl
  rw [plainCmp] at firstStep
  rw [secondEvent] at secondStep
  exact ⟨⟨rfl, cursor.live, cursor.frame⟩, firstStep.append secondStep⟩

theorem cmp_imm_branch {profile : Profile} {initial s : State} {site taken : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (dst : Reg) (value : BitVec 12) (bound : site + 1 < 34) (relative : site+1 ≤ taken)
    (cmpAt : (instructions profile)[site]! = .addSubImm .W32 .SUBS .xzr dst value false)
    (branchAt : (instructions profile)[site+1]! = .bCond .NE (BitVec.ofNat 64 (4 * (taken - (site+1))))) :
    let a := s.readReg32 dst
    let b := value.zeroExtend 32
    let target := if a = b then site+2 else taken
    let after := compare32 s a b (sitePC initial.pc target)
    Cursor profile initial target after ∧
      Segment profile initial.pc (continuation initial) s [plain initial site, plain initial (site+1)] after := by
  apply branch_after_compare entry cursor _ _ bound relative _ _ branchAt
  · rw [cmpAt]
    have advance : s.pc + 4#64 = sitePC initial.pc (site+1) := by rw [cursor.atSite, site_advance]
    rw [← advance]
    simp [Program.evalInst, execInstWithSvc, evalAddSub, compare32, State.readReg]
    rfl
  · rw [cmpAt]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Observation)) cursor.atSite

theorem cmp_reg_branch {profile : Profile} {initial s : State} {site taken : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (dst src : Reg) (bound : site + 1 < 34) (relative : site+1 ≤ taken)
    (cmpAt : (instructions profile)[site]! = .addSubShift .W32 .SUBS .xzr dst src .LSL 0)
    (branchAt : (instructions profile)[site+1]! = .bCond .NE (BitVec.ofNat 64 (4 * (taken - (site+1))))) :
    let a := s.readReg32 dst
    let b := s.readReg32 src
    let target := if a = b then site+2 else taken
    let after := compare32 s a b (sitePC initial.pc target)
    Cursor profile initial target after ∧
      Segment profile initial.pc (continuation initial) s [plain initial site, plain initial (site+1)] after := by
  apply branch_after_compare entry cursor _ _ bound relative _ _ branchAt
  · rw [cmpAt]
    have advance : s.pc + 4#64 = sitePC initial.pc (site+1) := by rw [cursor.atSite, site_advance]
    rw [← advance]
    simp [Program.evalInst, execInstWithSvc, evalAddSub, compare32, State.readReg, shiftVal, shift32]
    rfl
  · rw [cmpAt]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Observation)) cursor.atSite

end Discv5.ShellEndpoint.ARM64
