import ImportedProofs.Secp256k1Verify.X86_64.PointChain
import ImportedProofs.Secp256k1Verify.X86_64.PublicCalls
import ImportedProofs.Secp256k1PointMul.X86_64.Equal
import ImportedProofs.Secp256k1PointAdd.X86_64.Public
import ImportedProofs.Secp256k1PointAffine.X86_64.Trace

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event read64_write64)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restricted_scoped)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private theorem PointCallAt.public {s t u v : Cpu} {site : Site}
    (a : PointCallAt s u site) (b : PointCallAt t v site)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    site.trace u = site.trace v :=
  site.trace_public a.pc (by rw [b.pc,pc]) (by rw [a.sp,b.sp,sp]) a.live b.live

private structure PointOperandsPublic (u v : Cpu) : Prop where
  pc : u.rip = v.rip
  sp : u.regs.get .rsp = v.regs.get .rsp
  destination : u.regs.get .rdi = v.regs.get .rdi
  first : u.regs.get .rsi = v.regs.get .rsi
  link : u.mem.readSize .q (u.regs.get .rsp) = v.mem.readSize .q (v.regs.get .rsp)

private theorem PointCallAt.operands_public {s t u v : Cpu} {site : Site} {auth : Authority}
    (h : Entry s auth) (a : PointCallAt s u site) (b : PointCallAt t v site)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    PointOperandsPublic (site.calledState u) (site.calledState v) ∧
      (site.child = .scalar ∨ site.child = .add →
        (site.calledState u).regs.get .rdx = (site.calledState v).regs.get .rdx) := by
  have pcB : v.rip = s.rip + BitVec.ofNat 64 site.argumentOffset := by rw [b.pc,pc]
  have readyA := site.prepare s.rip u a.pc a.live
  have readyB := site.prepare s.rip v pcB b.live
  have target := h.near site.child.entryOffset (by cases site <;> decide)
  have l := Site.branch_effect readyA target
  have r := Site.branch_effect readyB target
  have stack : u.regs.get .rsp = v.regs.get .rsp := by rw [a.sp,b.sp,sp]
  refine ⟨⟨l.1.trans r.1.symm,?_,?_,?_,?_⟩,?_⟩
  · unfold Site.calledState Site.preparedState
    rw [l.2.1,r.2.1,Regs.get_set_same,Regs.get_set_same,stack]
  · unfold Site.calledState Site.preparedState
    rw [l.2.1,r.2.1,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide),
      readyA.destination,readyB.destination,stack]
  · unfold Site.calledState Site.preparedState
    rw [l.2.1,r.2.1,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide),
      readyA.first,readyB.first,stack]
  · unfold Site.calledState Site.preparedState
    rw [l.2.1,r.2.1,Regs.get_set_same,Regs.get_set_same,l.2.2.1,r.2.2.1,read64_write64,read64_write64]
  · intro kind
    unfold Site.calledState Site.preparedState
    rw [l.2.1,r.2.1,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide),
      readyA.second,readyB.second]
    rcases kind with kind | kind <;> rw [kind,stack]

private theorem PointMulTrace.public {s t u v : Cpu} {site : Site} {auth : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (kind : site.child = .scalar)
    {x y : List Event} (a : PointMulTrace s u site x) (b : PointMulTrace t v site y) : x = y := by
  obtain ⟨atA,left,e,cpuA,walkedA,rfl⟩ := a
  obtain ⟨atB,traceB⟩ := b
  have base : scalarBase t = scalarBase s := by unfold scalarBase; rw [pc]
  rw [base] at traceB
  obtain ⟨right,f,cpuB,walkedB,rfl⟩ := traceB
  have p := atA.operands_public h atB pc sp
  have same : Secp256k1PointMul.X86_64.SamePublic left right := by
    constructor <;> rw [cpuA,cpuB]
    exact p.1.sp
    exact p.2 (.inl kind)
    exact p.1.first
    exact p.1.destination
    exact p.1.link
  exact congrArg₂ List.append (atA.public atB pc sp) (Secp256k1PointMul.X86_64.CallableTrace.public same walkedA walkedB)

private theorem PointAddTrace.public {s t u v outA outB : Cpu} {auth : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {x y : List Event} (a : PointAddTrace s u outA x) (b : PointAddTrace t v outB y) : x = y := by
  obtain ⟨atA,left,e,cpuA,walkedA,rfl⟩ := a
  obtain ⟨atB,traceB⟩ := b
  have base : sumBase t = sumBase s := by unfold sumBase; rw [pc]
  rw [base] at traceB
  obtain ⟨right,f,cpuB,walkedB,rfl⟩ := traceB
  have p := atA.operands_public h atB pc sp
  have same : Secp256k1PointAdd.X86_64.SamePublic left right := by
    constructor <;> try rw [cpuA,cpuB]
    · exact p.1.sp
    · intro input
      cases input
      · exact p.1.first
      · exact p.2 (.inr rfl)
    · exact p.1.destination
    · exact p.1.link
  exact congrArg₂ List.append (atA.public atB pc sp) (walkedA.public_trace same walkedB)

private theorem AffineTrace.public {s t u v : Cpu} {auth other : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {x y : List Event} (a : AffineTrace s u auth x) (b : AffineTrace t v other y) : x = y := by
  obtain ⟨atA,left,rfl⟩ := a
  obtain ⟨atB,right,rfl⟩ := b
  have p := (atA.operands_public h atB pc sp).1
  have same : Secp256k1PointAffine.X86_64.PublicInputs (Site.normalize.calledState u)
      (Site.normalize.calledState v) := ⟨p.pc,p.sp,p.destination,p.first,p.link⟩
  exact congrArg₂ List.append (atA.public atB pc sp)
    (Secp256k1PointAffine.X86_64.trace_public left.restrict right.restrict
      (restricted_scoped _ _) (restricted_scoped _ _) same)

theorem PointsTrace.public {s t u v : Cpu} {auth other : Authority} (h : Entry s auth)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    {x y : List Event} (a : PointsTrace s u auth x) (b : PointsTrace t v other y) : x = y := by
  obtain ⟨_,_,_,_,_,_,_,la,lb,lc,ld,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,_,ra,rb,rc,rd,rfl⟩ := b
  rw [la.public h pc sp rfl ra,lb.public h pc sp rfl rb,lc.public h pc sp rc,ld.public h pc sp rd]

end Discv5.Imported.Secp256k1Verify.X86_64
