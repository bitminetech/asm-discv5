import ImportedProofs.Secp256k1Verify.RISCV64.PointChain
import ImportedProofs.Secp256k1Verify.RISCV64.PublicCalls
import ImportedProofs.Secp256k1PointAffine.RISCV64.Public

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (observations)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private theorem PointCallAt.public {s t u v : CPU} {site : Site}
    (a : PointCallAt s u site) (b : PointCallAt t v site)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations site.path u = observations site.path v :=
  site.trace_public (by rw [a.pc,b.pc,pc]) (by rw [a.sp,b.sp,sp]) (by rw [a.orderPtr,b.orderPtr,pc])

private structure PointOperandsPublic (u v : CPU) : Prop where
  pc : u.pc = v.pc
  sp : u.reg 2 = v.reg 2
  destination : u.reg 10 = v.reg 10
  first : u.reg 11 = v.reg 11
  link : u.reg 1 = v.reg 1

private theorem PointCallAt.operands_public {s t u v : CPU} {site : Site}
    (a : PointCallAt s u site) (b : PointCallAt t v site)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    PointOperandsPublic (site.calledState u) (site.calledState v) ∧
      (site.child = .scalar ∨ site.child = .add →
        (site.calledState u).reg 12 = (site.calledState v).reg 12) := by
  have pcB : v.pc = s.pc + BitVec.ofNat 64 site.argumentOffset := by rw [b.pc,pc]
  have l : CallOperands site s.pc u (site.calledState u) := site.operands s.pc u a.pc
  have r : CallOperands site s.pc v (site.calledState v) := site.operands s.pc v pcB
  have stack : u.reg 2 = v.reg 2 := by rw [a.sp,b.sp,sp]
  refine ⟨⟨l.pc.trans r.pc.symm, l.stack.trans (stack.trans r.stack.symm),
    by rw [l.destination,r.destination,stack],by rw [l.first,r.first,stack],
    l.link.trans r.link.symm⟩,?_⟩
  intro child
  rcases child with child | child <;> rw [l.second,r.second,child,stack]

private theorem PointMulTrace.public {s t u v : CPU} {site : Site}
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) (kind : site.child = .scalar)
    {x y : List (List Access)} (a : PointMulTrace s u site x) (b : PointMulTrace t v site y) : x = y := by
  obtain ⟨atA, left, e, cpuA, walkedA, rfl⟩ := a
  obtain ⟨atB, traceB⟩ := b
  have base : scalarBase t = scalarBase s := by unfold scalarBase; rw [pc]
  rw [base] at traceB
  obtain ⟨right, f, cpuB, walkedB, rfl⟩ := traceB
  have p := atA.operands_public atB pc sp
  have same : Secp256k1PointMul.RISCV64.SamePublic left.cpu right.cpu := by
    rw [cpuA,cpuB]
    exact ⟨p.1.sp,p.1.destination,p.1.first,p.2 (.inl kind),p.1.link⟩
  exact congrArg₂ List.append (atA.public atB pc sp) (walkedA.public walkedB same)

private theorem PointAddTrace.public {s t u v : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    {x y : List (List Access)} (a : PointAddTrace s u x) (b : PointAddTrace t v y) : x = y := by
  obtain ⟨atA,left,cpuA,rfl⟩ := a
  obtain ⟨atB,traceB⟩ := b
  have base : sumBase t = sumBase s := by unfold sumBase; rw [pc]
  rw [base] at traceB
  obtain ⟨right,cpuB,rfl⟩ := traceB
  have p := atA.operands_public atB pc sp
  have same : Secp256k1PointAdd.RISCV64.SamePublic left.cpu right.cpu := by
    rw [cpuA,cpuB]
    exact ⟨p.1.pc,p.1.sp,p.1.first,p.2 (.inr rfl),p.1.destination,p.1.link⟩
  exact congrArg₂ List.append (atA.public atB pc sp) (Secp256k1PointAdd.RISCV64.public_trace same)

private theorem AffineTrace.public {s t u v : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    {x y : List (List Access)} (a : AffineTrace s u x) (b : AffineTrace t v y) : x = y := by
  obtain ⟨atA,left,seqA,pa,rfl⟩ := a
  obtain ⟨atB,right,seqB,pb,rfl⟩ := b
  have p := (atA.operands_public atB pc sp).1
  have same : Secp256k1PointAffine.RISCV64.SamePublic
      (Secp256k1PointAffine.RISCV64.wrapperView (Site.normalize.calledState u))
      (Secp256k1PointAffine.RISCV64.wrapperView (Site.normalize.calledState v)) :=
    ⟨p.pc,p.sp,p.destination,p.first,p.link⟩
  exact congrArg₂ List.append (atA.public atB pc sp) (seqA.public_trace left.scoped right.scoped pa pb same)

theorem PointsTrace.public {s t u v : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    {x y : List (List Access)} (a : PointsTrace s u x) (b : PointsTrace t v y) : x = y := by
  obtain ⟨_,_,_,_,_,_,_,la,lb,lc,ld,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,_,ra,rb,rc,rd,rfl⟩ := b
  rw [la.public pc sp rfl ra,lb.public pc sp rfl rb,lc.public pc sp rc,ld.public pc sp rd]

end Discv5.Imported.Secp256k1Verify.RISCV64
