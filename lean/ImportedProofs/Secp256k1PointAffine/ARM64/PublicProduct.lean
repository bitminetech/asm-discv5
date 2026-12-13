import ImportedProofs.Secp256k1PointAffine.ARM64.ScheduledReplay
import Proofs.P256ModPow.ARMPublicCall

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.P256.ModMul.ARM64 (Operands publicArgs serial_effect)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow multiplyBase checkedFlow operations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure SuffixPublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  xy : s.readReg64 .x19 = t.readReg64 .x19
  point : s.readReg64 .x20 = t.readReg64 .x20
  constants : s.readReg64 .x28 = t.readReg64 .x28

private theorem ProductSite.arguments_public (site : ProductSite) {s t : Arm64.State}
    (h : SuffixPublic s t) : site.arguments s = site.arguments t := by
  cases site <;> simp only [ProductSite.arguments, h.xy, h.point, h.sp]

theorem ProductSite.public_pc (site : ProductSite) (s : Arm64.State)
    (operands : Operands (site.callee s)) : (site.result s).pc = s.pc + 20#64 := by
  obtain ⟨_, _, _, pc, _⟩ := serial_effect _ operands
  exact pc.trans (site.link s)

theorem ProductSite.public_live (site : ProductSite) {s : Arm64.State}
    (h : Operands (site.callee s)) (running : s.status = .Running) :
    (site.result s).status = .Running := by
  obtain ⟨_, _, _, _, status⟩ := serial_effect _ h
  exact status.trans ((site.prepare_effect s).status.trans running)

attribute [local irreducible] ProductSite.result

theorem ProductSite.public_state (site : ProductSite) {s t : Arm64.State} (h : SuffixPublic s t)
    (os : Operands (site.callee s)) (ot : Operands (site.callee t)) :
    SuffixPublic (site.result s) (site.result t) := by
  refine ⟨?_, (site.stack s).trans (h.sp.trans (site.stack t).symm), ?_, ?_, ?_⟩
  · rw [site.public_pc _ os, site.public_pc _ ot, h.pc]
  · exact (site.saved s 19#5 (by decide) (by decide)).trans
      (h.xy.trans (site.saved t 19#5 (by decide) (by decide)).symm)
  · exact (site.saved s 20#5 (by decide) (by decide)).trans
      (h.point.trans (site.saved t 20#5 (by decide) (by decide)).symm)
  · exact (site.saved s 28#5 (by decide) (by decide)).trans
      (h.constants.trans (site.saved t 28#5 (by decide) (by decide)).symm)

private theorem ProductSite.public_callee (site : ProductSite) {s t : Arm64.State}
    (h : SuffixPublic s t) (pc : (site.callee s).pc = (site.callee t).pc) :
    PublicRegisters publicArgs (site.callee s) (site.callee t) := by
  have l := site.inputs s
  have r := site.inputs t
  have args := site.arguments_public h
  refine ⟨pc, l.stack.trans (h.sp.trans r.stack.symm), ?_⟩
  intro reg used
  simp only [publicArgs, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with eq | eq | eq | eq | eq <;> subst reg
  · rw [show Arm64.Reg.gpr 0#5 = .x0 from rfl, l.destination, r.destination, args]
  · rw [show Arm64.Reg.gpr 1#5 = .x1 from rfl, l.left, r.left, args]
  · rw [show Arm64.Reg.gpr 2#5 = .x2 from rfl, l.right, r.right, args]
  · exact l.modulus.trans (h.constants.trans r.modulus.symm)
  · rw [show Arm64.Reg.gpr 30#5 = .lr from rfl, site.link, site.link, h.pc]

private theorem ProductSite.public_preparation (site : ProductSite) {s t : Arm64.State}
    (h : SuffixPublic s t) (slive : s.status = .Running) (tlive : t.status = .Running) :
    decodedEvents site.prepare s = decodedEvents site.prepare t := by
  have regs : PublicRegisters [19#5, 20#5, 28#5] s t := ⟨h.pc, h.sp, by
    intro r used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with eq | eq | eq <;> subst r
    · exact h.xy
    · exact h.point
    · exact h.constants⟩
  let plan := fixedRegisters [19#5, 20#5, 28#5] site.prepare
  have ops : operations plan = site.prepare := by cases site <;> rfl
  have checked : checkedFlow [19#5, 20#5, 28#5] plan = true := by cases site <;> decide +kernel
  have flags : Crypto.AES128CTR.ARM64.needsFlags (operations plan) = false := by cases site <;> rfl
  have liveS : (runDecoded (operations plan) s).status = .Running := by
    rw [ops]
    exact (site.prepare_effect s).status.trans slive
  have liveT : (runDecoded (operations plan) t).status = .Running := by
    rw [ops]
    exact (site.prepare_effect t).status.trans tlive
  have equal := (paired_flow plan regs (by rw [flags]; intro impossible; cases impossible) checked liveS liveT).1
  rwa [ops] at equal

private theorem ProductSite.public_branch (site : ProductSite) {s t : Arm64.State}
    (h : SuffixPublic s t) :
    instructionObservation site.call (site.prepared s) = instructionObservation site.call (site.prepared t) := by
  have l := site.prepare_effect s
  have r := site.prepare_effect t
  have pc : (site.prepared s).pc = (site.prepared t).pc := by rw [l.pc, r.pc, h.pc]
  have sp := l.stack.trans (h.sp.trans r.stack.symm)
  exact call_observation_public _ pc sp

theorem ProductSite.public_events (site : ProductSite) {base : Word} {s t : Arm64.State}
    (h : SuffixPublic s t) (pos : s.pc = base + BitVec.ofNat 64 site.offset)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (operandsS : Operands (site.callee s)) (operandsT : Operands (site.callee t))
    (loadS : (images base .multiply).CodeLoaded s.mem)
    (loadT : (images base .multiply).CodeLoaded t.mem) :
    productEvents site s = productEvents site t := by
  have calleePC (u : Arm64.State) (location : u.pc = base + BitVec.ofNat 64 site.offset) :
      (site.callee u).pc = multiplyBase (powBase base) + BitVec.ofNat 64 0 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using site.target location
  have pcS := calleePC s pos
  have pcT := calleePC t (h.pc.symm.trans pos)
  have codeS : (images base .multiply).CodeLoaded (site.callee s).mem := (site.inputs s).memory.symm ▸ loadS
  have codeT : (images base .multiply).CodeLoaded (site.callee t).mem := (site.inputs t).memory.symm ▸ loadT
  have doneS : (site.result s).status = .Running := site.public_live operandsS liveS
  have doneT : (site.result t).status = .Running := site.public_live operandsT liveT
  unfold ProductSite.result at doneS doneT
  obtain ⟨_, walkS⟩ := fragment_replay Crypto.P256.ModMul.ARM64.verified_code.2 pcS codeS doneS
  obtain ⟨_, walkT⟩ := fragment_replay Crypto.P256.ModMul.ARM64.verified_code.2 pcT codeT doneT
  have child := Crypto.P256.ModMul.ARM64.public_trace walkS walkT (site.public_callee h (pcS.trans pcT.symm))
  rw [walkS.decoded_events, walkT.decoded_events] at child
  unfold productEvents
  rw [site.public_preparation h liveS liveT, site.public_branch h, child]

end Discv5.Imported.Secp256k1PointAffine.ARM64
