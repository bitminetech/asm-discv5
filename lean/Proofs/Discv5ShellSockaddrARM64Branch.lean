import Proofs.Discv5ShellSockaddrARM64Prepare

namespace Discv5.ShellSockaddr.ARM64

open Arm64 Discv5.Baseline

structure Cursor (profile : Profile) (initial : State) (site : Nat) (current : State) : Prop where
  atSite : current.pc = sitePC initial.pc site
  live : current.status = .Running
  frame : Frame (output initial) initial.mem current.mem

abbrev Cursor.state {profile : Profile} {initial current : State} {site : Nat}
    (_ : Cursor profile initial site current) : State := current

/-- A comparison followed by its neighboring B.NE. Displacements in this
symbol are forward and measured in instruction words from the B.NE itself. -/
theorem cmp_branch {profile : Profile} {initial s : State} {site taken : Nat}
    (entry : Entry profile initial) (cursor : Cursor profile initial site s)
    (dst : Reg) (value : BitVec 12) (bound : site + 1 < profile.words.length)
    (relative : site + 1 ≤ taken)
    (cmpAt : (instructions profile)[site]! = .addSubImm .W64 .SUBS .xzr dst value false)
    (branchAt : (instructions profile)[site+1]! = .bCond .NE (BitVec.ofNat 64 (4 * (taken - (site+1))))) :
    let target := if s.readReg64 dst = value.zeroExtend 64 then site+2 else taken
    let after := compare s (s.readReg64 dst) (value.zeroExtend 64) (sitePC initial.pc target)
    Cursor profile initial target after ∧
      Segment profile initial.pc (continuation initial) s [plain initial site, plain initial (site+1)] after := by
  dsimp only
  let compared := compare s (s.readReg64 dst) (value.zeroExtend 64) (sitePC initial.pc (site+1))
  have comparedAt : compared.pc = sitePC initial.pc (site+1) := rfl
  have cmpStep : (program profile initial.pc).evalInst (instructions profile)[site]! s = compared := by
    rw [cmpAt, eval_compare, cursor.atSite, site_advance]
  have second : (program profile initial.pc).evalInst (instructions profile)[site+1]! compared =
      compare s (s.readReg64 dst) (value.zeroExtend 64)
        (sitePC initial.pc (if s.readReg64 dst = value.zeroExtend 64 then site + 2 else taken)) := by
    rw [branchAt]
    change (program profile initial.pc).evalInst (.bCond .NE _) (compare s _ _ _) = _
    rw [eval_bne]
    by_cases eq : s.readReg64 dst = value.zeroExtend 64
    · simp only [eq, if_pos, compare, site_advance]
    · simp only [eq, if_false, compare]
      have targetPC : sitePC initial.pc (site+1) + BitVec.ofNat 64 (4 * (taken - (site+1))) =
          sitePC initial.pc taken := by
        unfold sitePC
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [targetPC]
  have firstStep := retire entry ⟨site, by omega⟩ cursor.atSite cursor.live cursor.frame cmpStep
  have secondStep := retire (current := compared) entry ⟨site+1, bound⟩ comparedAt cursor.live cursor.frame second
  have firstEvent : observe (instructions profile)[site]! s = plain initial site := by
    rw [cmpAt]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Observation)) cursor.atSite
  have secondEvent : observe (instructions profile)[site+1]! compared = plain initial (site+1) := by
    rw [branchAt]
    rfl
  rw [firstEvent] at firstStep
  rw [secondEvent] at secondStep
  exact ⟨⟨rfl, cursor.live, cursor.frame⟩, firstStep.append secondStep⟩

end Discv5.ShellSockaddr.ARM64
