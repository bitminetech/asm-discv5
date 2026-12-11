import ImportedProofs.Discv5RandomARM64.BoundedTrace
import ImportedProofs.Discv5ARM64SHA256Schedule

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word linkState returned)
open Discv5.ARM64.SHA256 (LinkedCall sha_linked_public)

set_option maxRecDepth 16384
set_option maxHeartbeats 2900000

structure PublicInputs (s t : State) : Prop where
  root : s.readReg64 .x0 = t.readReg64 .x0
  destination : s.readReg64 .x1 = t.readReg64 .x1
  length : s.readReg64 .x2 = t.readReg64 .x2
  stack : s.sp = t.sp
  returnPC : s.readReg64 .lr = t.readReg64 .lr

structure PublicBody (s t : State) : Prop where
  root : s.readReg64 .x19 = t.readReg64 .x19
  destination : s.readReg64 .x20 = t.readReg64 .x20
  length : remaining s = remaining t
  stack : s.sp = t.sp

theorem public_loop_entry {s t : State} (shared : PublicInputs s t) : PublicBody (loopStart s) (loopStart t) := by
  have first := loop_entry_registers s
  have other := loop_entry_registers t
  exact ⟨first.root.trans (shared.root.trans other.root.symm),
    first.destination.trans (shared.destination.trans other.destination.symm),
    congrArg BitVec.toNat (first.length.trans (shared.length.trans other.length.symm)),
    first.stack.trans (congrArg (· - 192#64) shared.stack |>.trans other.stack.symm)⟩

theorem PublicBody.count {s t : State} (shared : PublicBody s t) : s.readReg64 .x21 = t.readReg64 .x21 :=
  BitVec.eq_of_toNat_eq shared.length

theorem PublicBody.next {base : Word} {s t l r : State} (shared : PublicBody s t)
    (first : BlockEffect base s l) (other : BlockEffect base t r) : PublicBody l r := by
  refine ⟨first.root.trans (shared.root.trans other.root.symm),?_,?_,
    first.stack.trans (shared.stack.trans other.stack.symm)⟩
  · rw [first.destination,other.destination,shared.destination,shared.length]
  · rw [first.remaining,other.remaining,shared.length]

private theorem iteration_child_prepared {base sha copy : Word} {calls : BranchWords} {s : State}
    (body : BodyAuthority base sha copy calls s) (pc : s.pc = base + 44#64)
    (positive : s.readReg64 .x21 ≠ 0#64) :
    let stage := afterGuard s
    let entry := linkState (prepared stage) sha
    (prepared stage).pc = base+112#64 ∧
    (Crypto.ARM64.Imported.program sha).CodeLoaded entry.mem := by
  let stage := afterGuard s
  have other := body_after_guard body
  obtain ⟨⟨h,k,c⟩,loaded⟩ := body_preparation_images other (body_key_access other) (body_counter_access other)
  have addr : stage.pc = base+48#64 := by
    change s.pc + (if s.readReg64 .x21 = 0#64 then 108#64 else 4#64) = _
    rw [if_neg positive,pc,BitVec.add_assoc]
    rfl
  exact ⟨(prepare_steps addr other.live (body_key_access other) (body_counter_access other) other.ownLoaded h k c).2,loaded⟩

theorem iteration_public {base sha copy : Word} {calls : BranchWords} {s t l r : State}
    {lg rg : BitVec 32} {ld rd : List InstructionObservation}
    {lc rc : List Discv5.Copy.ARM64.Observation}
    (left : BodyAuthority base sha copy calls s) (right : BodyAuthority base sha copy calls t)
    (lp : s.pc = base + 44#64) (rp : t.pc = base + 44#64)
    (shared : PublicBody s t) (positive : s.readReg64 .x21 ≠ 0#64)
    (a : Iteration base sha copy calls s l (message s) lg ld lc)
    (b : Iteration base sha copy calls t r (message t) rg rd rc) :
    iterationObservations base sha copy s ld lc = iterationObservations base sha copy t rd rc := by
  let ls := afterGuard s
  let rs := afterGuard t
  have positive' := fun h => positive (shared.count.trans h)
  have lbody := body_after_guard left
  have rbody := body_after_guard right
  let lkey := body_key_access lbody
  let rkey := body_key_access rbody
  let lctr := body_counter_access lbody
  let rctr := body_counter_access rbody
  obtain ⟨lpc,limage⟩ := iteration_child_prepared left lp positive
  obtain ⟨rpc,rimage⟩ := iteration_child_prepared right rp positive'
  change (prepared ls).pc = base+112#64 at lpc
  change (prepared rs).pc = base+112#64 at rpc
  obtain ⟨lSha,lCopy,lCall,lEntry,lDone,rfl⟩ := a.child
  obtain ⟨rSha,rCopy,rCall,rEntry,rDone,rfl⟩ := b.child
  obtain ⟨lsp,lx0,lx1,_,_,_⟩ := child_setup ls sha lkey
  obtain ⟨rsp,rx0,rx1,_,_,_⟩ := child_setup rs sha rkey
  have stageStack : ls.sp = rs.sp := shared.stack
  have shaReturn : (shaInput s sha).readReg64 .lr = (shaInput t sha).readReg64 .lr := by
    change (prepared ls).pc + 4#64 = (prepared rs).pc + 4#64
    rw [lpc,rpc]
  have digestEq := sha_linked_public sha _ _ lSha rSha _ _ 64 64 lg rg ld rd
    (child_permissions ls sha lbody.child lkey lctr lbody.live limage)
    (child_permissions rs sha rbody.child rkey rctr rbody.live rimage)
    lCall rCall ⟨lx0.trans (stageStack.trans rx0.symm),
      lx1.trans (congrArg (· + 64#64) stageStack |>.trans rx1.symm),
      lsp.trans (stageStack.trans rsp.symm),shaReturn,rfl,(message_size _).trans (message_size _).symm⟩
  have lregs := sha_registers lkey lCall
  have rregs := sha_registers rkey rCall
  have lstk : lSha.sp = s.sp := lregs.stack
  have rstk : rSha.sp = t.sp := rregs.stack
  have destEq : lSha.readReg64 .x20 = rSha.readReg64 .x20 :=
    lregs.destination.trans (shared.destination.trans rregs.destination.symm)
  have leftCount : remaining lSha = remaining s := congrArg BitVec.toNat lregs.remaining
  have rightCount : remaining rSha = remaining t := congrArg BitVec.toNat rregs.remaining
  have lAfter : lSha.pc = base+116#64 := by
    rw [lCall.returnAddress]
    change (prepared ls).pc + 4#64 = _
    rw [lpc,BitVec.add_assoc]
    rfl
  have rAfter : rSha.pc = base+116#64 := by
    rw [rCall.returnAddress]
    change (prepared rs).pc + 4#64 = _
    rw [rpc,BitVec.add_assoc]
    rfl
  have lin := copy_input_registers lSha copy
  have rin := copy_input_registers rSha copy
  have copyContext : Discv5.Copy.ARM64.PublicEq (copyInput lSha copy) (copyInput rSha copy) := by
    refine ⟨rfl,lin.destination.trans (destEq.trans rin.destination.symm),?_,?_,?_,?_⟩
    · exact lin.source.trans ((congrArg (· + 64#64) (lstk.trans (shared.stack.trans rstk.symm))).trans rin.source.symm)
    · rw [lin.length,rin.length,leftCount,rightCount,shared.length]
    · exact lin.stack.trans (lstk.trans (shared.stack.trans (rstk.symm.trans rin.stack.symm)))
    · exact (copy_continuation lAfter).trans (copy_continuation rAfter).symm
  have copyEq := (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ lEntry rEntry copyContext lDone rDone).1
  rw [iterationObservations,iterationObservations,shared.stack,shared.root,digestEq,copyEq]

theorem ObservedLoop.unique {base sha copy : Word} {calls : BranchWords} {fpcr : BitVec 32}
    {s l r : State} {leftEvents rightEvents : List InstructionObservation}
    (left : ObservedLoop base sha copy calls fpcr s leftEvents l)
    (right : ObservedLoop base sha copy calls fpcr s rightEvents r) :
    l = r ∧ leftEvents = rightEvents := by
  induction left generalizing rightEvents r with
  | zero empty =>
    cases right with
    | zero => exact ⟨rfl,rfl⟩
    | more nonempty _ _ => exact False.elim (nonempty empty)
  | more nonempty first _ ih =>
    cases right with
    | zero empty => exact False.elim (nonempty empty)
    | more _ other rest =>
      obtain ⟨eq,shaEq,copyEq⟩ := first.deterministic other
      obtain ⟨same,events⟩ := ih (eq.symm ▸ rest)
      exact ⟨same,by rw [shaEq,copyEq,events]⟩

theorem ObservedLoop.public_trace {base sha copy : Word} {calls : BranchWords} {lg rg : BitVec 32}
    {s t l r : State} {leftEvents rightEvents : List InstructionObservation}
    (left : ObservedLoop base sha copy calls lg s leftEvents l)
    (right : ObservedLoop base sha copy calls rg t rightEvents r)
    (la : BodyAuthority base sha copy calls s) (ra : BodyAuthority base sha copy calls t)
    (lp : s.pc = base+44#64) (rp : t.pc = base+44#64) (shared : PublicBody s t) :
    leftEvents = rightEvents := by
  induction left generalizing t rightEvents r with
  | zero empty =>
    cases right with
    | zero => rw [shared.stack]
    | more positive _ _ => exact False.elim (positive (shared.count.symm.trans empty))
  | more positive first _ ih =>
    cases right with
    | zero empty => exact False.elim (positive (shared.count.trans empty))
    | more _ other rest =>
      have head := iteration_public la ra lp rp shared positive first other
      have leftStep := block_effect la first
      have rightStep := block_effect ra other
      have tail := ih rest (next_body la leftStep) (next_body ra rightStep) leftStep.pc rightStep.pc
        (shared.next leftStep rightStep)
      rw [head,tail]

theorem Certified.unique {base sha copy : Word} {calls : BranchWords} {fpcr : BitVec 32}
    {s l r : State} {leftEvents rightEvents : List InstructionObservation}
    (left : Certified base sha copy calls s l leftEvents fpcr)
    (right : Certified base sha copy calls s r rightEvents fpcr) :
    (l,leftEvents) = (r,rightEvents) := by
  obtain ⟨a,ls,lh,rfl,rfl⟩ := left.observations
  obtain ⟨b,rs,rh,rfl,rfl⟩ := right.observations
  obtain ⟨state,events⟩ := lh.unique rh
  rw [state,events]

theorem Certified.public_trace {base sha copy : Word} {calls : BranchWords} {lg rg : BitVec 32}
    {s t l r : State} {leftEvents rightEvents : List InstructionObservation}
    (leftEntry : Entry base sha copy calls s) (rightEntry : Entry base sha copy calls t)
    (shared : PublicInputs s t)
    (left : Certified base sha copy calls s l leftEvents lg)
    (right : Certified base sha copy calls t r rightEvents rg) :
    leftEvents = rightEvents := by
  obtain ⟨a,ls,lh,_,rfl⟩ := left.observations
  obtain ⟨b,rs,rh,_,rfl⟩ := right.observations
  have loop := lh.public_trace rh (loop_entry_authority leftEntry) (loop_entry_authority rightEntry)
    (initial_steps leftEntry).2 (initial_steps rightEntry).2 (public_loop_entry shared)
  rw [shared.stack,shared.returnPC,loop]

end Discv5.Random.ARM64
