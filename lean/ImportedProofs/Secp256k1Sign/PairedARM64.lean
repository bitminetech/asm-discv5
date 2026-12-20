import ImportedProofs.Secp256k1Sign.JoinedARM64

namespace Discv5.IDSign.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

private theorem shared_schedule {layout : LinkLayout} {p q b d : Address} {x y : Input}
    {s t first second : State} {l : Nested false .linux b} {r : Nested false .linux d}
    {one two : BorrowScope} (a : Launch layout p s x l) (z : Launch layout q t y r)
    (loan : Loan l one) (loan' : Loan r two) (k j : Nat)
    (left : BorrowEnvironment one (fun _ => True)) (right : BorrowEnvironment two (fun _ => True))
    (oneCPU : CPUProjection l.cpu = CPUProjection first)
    (oneCells : SameCellsOn one.protected l.cpu.mem first.mem)
    (twoCPU : CPUProjection r.cpu = CPUProjection second)
    (twoCells : SameCellsOn two.protected r.cpu.mem second.mem)
    (start : p = q) (target : b = d) (stack : s.sp = t.sp)
    (key : s.readReg64 .x19 = t.readReg64 .x19) (dst : s.readReg64 .x24 = t.readReg64 .x24)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, Scheduled l left k first events u ∧ Scheduled r right j second events v ∧
      u.readReg64 .x0 = v.readReg64 .x0 := by
  subst q d
  obtain ⟨u,v,events,run,run',_,_,eq⟩ :=
    launch_pair a z loan loan' k j left right oneCPU oneCells twoCPU twoCells stack key dst release
  exact ⟨u,v,events,run,run',eq⟩

structure SharedCall (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  key : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x4 = t.readReg64 .x4
  release : status (reference (inputs s)) = status (reference (inputs t))

variable {layout : LinkLayout} {s t : State} {a b : Authority}

/-- Both invocations run through the wrapper, signing routine and return.
    Only the signing segment is shared here. The public copy and hash
    arguments can still differ between the two invocations. -/
theorem Resources.paired_signer (l : Resources layout s a) (r : Resources layout t b)
    (first second : BitVec 32) (left : Peers layout s) (right : Peers layout t)
    (k j : Nat) (same : SharedCall s t) :
    ∃ before₁ before₂ middle after₁ after₂ child₁ child₂ out₁ out₂ final₁ final₂,
      Execution layout s a left k before₁ middle after₁ child₁ out₁ final₁ ∧
      Execution layout t b right j before₂ middle after₂ child₂ out₂ final₂ ∧
      Returned s final₁ (out₁.readReg64 .x0) ∧ Returned t final₂ (out₂.readReg64 .x0) ∧
      out₁.readReg64 .x0 = out₂.readReg64 .x0 := by
  obtain ⟨before₁,prior₁,child₁,c,one⟩ := l.enter first left k
  obtain ⟨before₂,prior₂,child₂,d,two⟩ := r.enter second right j
  obtain ⟨out₁,out₂,middle,ra,rb,eq⟩ := shared_schedule one.call two.call one.loan two.loan
    (k + before₁.length) (j + before₂.length) left right one.cpu one.memory two.cpu two.memory
    same.pc (by rw [same.pc]) (by rw [one.hash.sp, two.hash.sp, same.sp])
    (by rw [one.hash.key, two.hash.key, same.key])
    (by rw [one.hash.output, two.hash.output, same.output]) same.release
  obtain ⟨after₁,final₁,path₁,ret₁⟩ := one.finish l ra
  obtain ⟨after₂,final₂,path₂,ret₂⟩ := two.finish r rb
  exact ⟨before₁,before₂,middle,after₁,after₂,child₁,child₂,out₁,out₂,final₁,final₂,
    path₁,path₂,ret₁,ret₂,eq⟩

theorem Resources.execute (h : Resources layout s a) (fpcr : BitVec 32) (env : Peers layout s)
    (tick : Nat) :
    ∃ before middle after actual out final,
      Execution layout s a env tick before middle after actual out final ∧
      Returned s final (out.readReg64 .x0) := by
  obtain ⟨before,_,middle,after,_,actual,_,out,_,final,_,run,_,ret,_,_⟩ :=
    h.paired_signer h fpcr fpcr env env tick tick ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨before,middle,after,actual,out,final,run,ret⟩

end Discv5.IDSign.ARM64
