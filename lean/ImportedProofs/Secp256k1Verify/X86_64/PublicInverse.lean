import ImportedProofs.Secp256k1Verify.X86_64.PublicCalls
import ImportedProofs.Secp256k1Verify.X86_64.InverseLocal
import Proofs.P256ModPow.X86PublicCall

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModMul.X86_64 (PublicPointers)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private theorem pointers {base : Val} {s t : Cpu}
    (sPC : s.rip = base + BitVec.ofNat 64 inverseSite.argumentOffset)
    (tPC : t.rip = base + BitVec.ofNat 64 inverseSite.argumentOffset)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (table : s.regs.get .r15 = t.regs.get .r15)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (target : canonical (base + BitVec.ofNat 64 inverseSite.child.entryOffset) = true) :
    PublicPointers (inverseSite.calledState s) (inverseSite.calledState t) := by
  have a := inverseSite.prepare base s sPC liveS
  have b := inverseSite.prepare base t tPC liveT
  have l := Site.branch_effect a target
  have r := Site.branch_effect b target
  constructor
  · unfold Site.calledState Site.preparedState
    rw [l.2.1,r.2.1,Regs.get_set_same,Regs.get_set_same,sp]
  all_goals
    unfold Site.calledState Site.preparedState
    rw [l.2.1,r.2.1,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide)]
    first | rw [a.destination,b.destination,sp] | rw [a.first,b.first,sp]
          | (rw [a.second,b.second]; rfl) | (rw [a.modulus,b.modulus,table]; rfl)

theorem InverseTrace.public {s t u v : Cpu} {auth : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    {x y : List Event} (a : InverseTrace s u x) (b : InverseTrace t v y) : x = y := by
  have bPC : v.rip = s.rip + BitVec.ofNat 64 inverseSite.argumentOffset := by rw [b.pc,pc]
  have sp : u.regs.get .rsp = v.regs.get .rsp := by rw [a.sp,b.sp,stack]
  have table : u.regs.get .r15 = v.regs.get .r15 := by rw [a.orderPtr,b.orderPtr,pc]
  have ptr := pointers a.pc bPC sp table a.live b.live (h.near _ (by decide))
  have sameBase : powerBase t = powerBase s := by unfold powerBase; rw [pc]
  obtain ⟨left, hl, el, rfl⟩ := a.child
  have tail := b.child
  unfold PowerTrace at tail
  rw [sameBase] at tail
  obtain ⟨right, hr, er, rfl⟩ := tail
  have child : left.trace = right.trace := left.public_trace
    ⟨by rw [hl,hr]; exact ptr, by rw [hl,hr,a.exponent,b.exponent], by rw [hl,hr,el,er,pc]⟩
  exact congrArg₂ List.append (inverseSite.trace_public a.pc bPC sp a.live b.live) child

end Discv5.Imported.Secp256k1Verify.X86_64
