import ImportedProofs.Discv5RandomRISCV64.Loop

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission KeepsEager sameExec)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

theorem SHARegionGrant.transfer {linked : LinkedImage} {s t : CPU}
    (grant : SHARegionGrant linked s) (sp : t.reg 2 = s.reg 2) (perms : SamePermission s t)
    (eager : KeepsEager s.mem t.mem)
    (kept : ∀ a, (callerImage (shaAddress linked)).Contains a → t.mem.read8 a = s.mem.read8 a) :
    SHARegionGrant linked t := by
  have stack : wholeFrame t = wholeFrame s := by unfold wholeFrame; rw [sp]
  refine ⟨sp.symm ▸ grant.bottom,sp.symm ▸ grant.top,sp.symm ▸ grant.aligned,
    stack.symm ▸ grant.separate,?_,?_,grant.imageFit,?_,?_,?_,?_,?_⟩
  · exact fun a h => permission_canRead perms eager _ _ (grant.read a (stack ▸ h))
  · exact fun a h => (permission_canWrite perms _ _).trans (grant.write a (stack ▸ h))
  · intro j hj
    have hit := caller_region_contains_offset (callerImage (shaAddress linked)) grant.imageFit j hj
    exact (kept _ hit).trans (grant.imageLoaded j hj)
  · exact permission_canRead perms eager _ _ grant.imageRead
  · exact (sameExec perms _ _).trans grant.imageExecutable
  · intro j hj
    change ((t.mem.perm _).w && !(t.mem.perm _).x) = false
    rw [← perms]
    exact grant.imageReadOnly j hj
  · exact (sameExec perms _ _).trans grant.tailExecutable

theorem prepare_permissions {s t : CPU} (sp : t.reg 2 = s.reg 2) (key : t.reg 9 = s.reg 9)
    (perms : SamePermission s t) (eager : KeepsEager s.mem t.mem)
    (grant : ∀ a ∈ prepareAccesses s, a.permitted s.mem = true) :
    ∀ a ∈ prepareAccesses t, a.permitted t.mem = true := by
  have addresses : prepareAccesses t = prepareAccesses s := by unfold prepareAccesses; rw [sp,key]
  intro a h
  have allowed := grant a (addresses ▸ h)
  cases a with
  | read addr width =>
    simp only [Access.permitted,Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1,permission_canRead perms eager _ _ allowed.2⟩
  | write addr width =>
    simp only [Access.permitted,Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1,(permission_canWrite perms _ _).trans allowed.2⟩
  | fetch addr width =>
    simp only [Access.permitted,Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1,(sameExec perms _ _).trans allowed.2⟩

structure DeploymentGrant (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (start : CPU) (entered : RegisterMachine) : Prop where
  sha : SHARegionGrant linked start
  prepare : ∀ a ∈ prepareAccesses start, a.permitted start.mem = true
  wrapperStack : (wrapperRegion linked).Disjoint (wholeFrame start)
  wrapperState : (wrapperRegion linked).Disjoint (stateRegion start)
  wrapperOutput : (wrapperRegion linked).Disjoint (outputRegion start)
  shaState : (callerImage (shaAddress linked)).Disjoint (stateRegion start)
  shaOutput : (callerImage (shaAddress linked)).Disjoint (outputRegion start)
  placement : ∀ a, ordinary a → p.ordinary a
  copy : ∀ digest q, digest.reg 2 = start.reg 2 → 0 < remaining digest →
    (outputRegion digest).Valid →
    (∀ a, (outputRegion digest).Contains a → (outputRegion start).Contains a) →
    VirtualState layout q (copyEntered linked digest) → SystemRegistersAgree entered q →
    RAMFrame ordinary entered q → CopyRegionGrant layout p linked (copyEntered linked digest) q

theorem DeploymentGrant.loopAdmission {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {linked : LinkedImage} {initial start : CPU} {entered : RegisterMachine}
    (g : DeploymentGrant layout ordinary p linked start entered) (basePerm : SamePermission initial start) :
    LoopAdmission layout ordinary p linked initial start entered := by
  refine ⟨g.wrapperStack,g.wrapperState,g.wrapperOutput,?_⟩
  intro s regions sp state sub untouched pc loaded exec perm eager positive
  let t := guardState s
  have spt : t.reg 2 = start.reg 2 := (guard_reg _ _).trans sp
  have keyt : t.reg 9 = start.reg 9 := (guard_reg _ _).trans state
  have memt : t.mem = s.mem := (guard_keeps s).2
  have pt : SamePermission start t := fun a => by rw [memt]; exact (basePerm a).symm.trans (perm a)
  have et : KeepsEager start.mem t.mem := by rw [memt]; exact eager
  have fs : wholeFrame t = wholeFrame start := by unfold wholeFrame; rw [spt]
  have ss : stateRegion t = stateRegion start := by unfold stateRegion; rw [keyt]
  have st : stateRegion s = stateRegion start := by unfold stateRegion; rw [state]
  have localState : (stateRegion start).Valid := st ▸ regions.state
  have gsha := g.sha.transfer spt pt et (fun a hit => by
    rw [memt]
    exact untouched a (fun h => g.sha.separate a ⟨h,hit⟩)
      (fun h => g.shaState a ⟨hit,counter_inside_state localState a h⟩)
      (fun h => g.shaOutput a ⟨hit,h⟩))
  refine ⟨prepare_permissions spt keyt pt et g.prepare,positive,pc,loaded,exec,gsha,
    ss.symm ▸ localState,?_,?_,?_,?_,?_,g.placement,?_⟩
  · intro a h
    have st' : stateRegion t = stateRegion s := ss.trans st.symm
    have fr' : wholeFrame t = wholeFrame s := by unfold wholeFrame; rw [guard_reg]
    exact regions.stateStack a ⟨st' ▸ h.2,fr' ▸ stack_region_inside t gsha.bottom a h.1⟩
  · intro a h
    exact g.shaState a ⟨h.2,ss ▸ h.1⟩
  · intro a h
    exact g.wrapperState a ⟨h.2,ss ▸ h.1⟩
  · intro a h
    exact g.wrapperStack a ⟨h.2,fs ▸ h.1⟩
  · intro j hj k hk eq
    have code := caller_region_contains_offset (wrapperRegion linked) (wrapped_fits linked) j
      (by change j < 156; rw [image_length] at hj; omega)
    have dst := caller_region_contains_offset (outputRegion s) regions.output k
      (Nat.lt_of_lt_of_le hk (Nat.min_le_left ..))
    exact g.wrapperOutput _ ⟨code,sub _ (eq.symm ▸ dst)⟩
  · intro digest q result _ view ready ram
    obtain ⟨_,stack,_,dest,count⟩ := sha_saved result
    have length : remaining digest = remaining s := congrArg BitVec.toNat (count.trans (guard_reg _ _))
    have dst : outputRegion digest = outputRegion s := by unfold outputRegion; rw [dest,guard_reg,length]
    apply g.copy digest q (stack.trans spt) ?_ (dst.symm ▸ regions.output)
      (fun a h => sub a (dst ▸ h)) view ready ram
    rw [length]
    by_contra h
    apply positive
    exact BitVec.eq_of_toNat_eq (by change remaining s = 0; omega)

end Discv5.Random.RISCV64
