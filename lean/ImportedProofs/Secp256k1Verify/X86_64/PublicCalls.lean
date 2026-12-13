import ImportedProofs.Secp256k1Verify.X86_64.PublicIO
import Proofs.P256ModMul.X86Access

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (leafTrace parentTrace)
open Crypto.P256.ModMul.X86_64 (InputValues PublicPointers public_trace)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem Site.trace_public (site : Site) {base : Val} {s t : Cpu}
    (pcS : s.rip = base + BitVec.ofNat 64 site.argumentOffset)
    (pcT : t.rip = base + BitVec.ofNat 64 site.argumentOffset)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : site.trace s = site.trace t := by
  have a := site.prepare base s pcS liveS
  have b := site.prepare base t pcT liveT
  have front := plain_trace (ops := site.arguments) (pcS.trans pcT.symm) a.live b.live (by
    cases site <;> intro i hi
    all_goals
      simp only [Site.arguments,Site.child,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩)
  unfold Site.trace Site.preparedState
  dsimp only
  rw [front,a.pc,b.pc,a.stack,b.stack,sp]

theorem Site.mul_trace_public (site : Site) (mul : site.child = .mul) {base : Val} {s t : Cpu}
    (atS : s.rip = base + BitVec.ofNat 64 site.argumentOffset)
    (atT : t.rip = base + BitVec.ofNat 64 site.argumentOffset)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (table : s.regs.get .r15 = t.regs.get .r15)
    (target : canonical (base + BitVec.ofNat 64 site.child.entryOffset) = true)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (inputsS : InputValues (site.calledState s)) (inputsT : InputValues (site.calledState t)) :
    site.mulTrace s = site.mulTrace t := by
  have a := site.prepare base s atS liveS
  have b := site.prepare base t atT liveT
  have A := Site.branch_effect a target
  have B := Site.branch_effect b target
  have equal : PublicPointers (site.calledState s) (site.calledState t) := by
    constructor
    · change (step site.branch (execute site.arguments s)).regs.get .rsp =
        (step site.branch (execute site.arguments t)).regs.get .rsp
      rw [A.2.1,B.2.1,Regs.get_set_same,Regs.get_set_same,sp]
    all_goals
      unfold Site.calledState Site.preparedState
      rw [A.2.1,B.2.1,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide)]
      first | rw [a.destination,b.destination,sp] | rw [a.first,b.first,sp]
            | rw [a.second,b.second,mul,sp] | rw [a.modulus,b.modulus,mul,table]
  unfold Site.mulTrace
  rw [site.trace_public atS atT sp liveS liveT]
  exact congrArg (_ ++ ·) (public_trace A.1 B.1 inputsS inputsT equal)

end Discv5.Imported.Secp256k1Verify.X86_64
