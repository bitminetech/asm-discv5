import ImportedProofs.Discv5RandomRISCV64.LocalResult

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager)

set_option maxRecDepth 1000000
set_option maxHeartbeats 3200000

attribute [local irreducible] staged

def wholeFrame (s : CPU) : Region := ⟨s.reg 2 - 480#64,688⟩

theorem sha_stack (linked : LinkedImage) (s : CPU) :
    (shaEntered linked s).reg 2 = s.reg 2 := by
  change ((staged linked s).put 1 (resumePC linked .sha)).reg 2 = _
  exact (reg_put _ _ _ _).trans (staged_preserves linked s 2 (by decide) (by decide) (by decide) (by decide))

theorem sha_saved {linked : LinkedImage} {s out : CPU}
    (result : CallResult (shaEntered linked s) out (message s)) :
    out.pc = wrappedAddress linked + 98#64 ∧ out.reg 2 = s.reg 2 ∧
    out.reg 9 = s.reg 9 ∧ out.reg 18 = s.reg 18 ∧ out.reg 19 = s.reg 19 := by
  have r9 := congrArg (fun v : Vector Addr 8 => v[1]) result.restored
  have r18 := congrArg (fun v : Vector Addr 8 => v[2]) result.restored
  have r19 := congrArg (fun v : Vector Addr 8 => v[3]) result.restored
  change out.reg 9 = ((staged linked s).put 1 (resumePC linked .sha)).reg 9 at r9
  change out.reg 18 = ((staged linked s).put 1 (resumePC linked .sha)).reg 18 at r18
  change out.reg 19 = ((staged linked s).put 1 (resumePC linked .sha)).reg 19 at r19
  refine ⟨result.pc.trans ?_,result.sp.trans (sha_stack linked s),r9.trans ?_,r18.trans ?_,r19.trans ?_⟩
  · change ((staged linked s).put 1 (resumePC linked .sha)).reg 1 = _
    exact (reg_put _ _ _ _).trans (by cases linked <;> rfl)
  all_goals
    exact (reg_put _ _ _ _).trans (staged_preserves linked s _ (by decide) (by decide) (by decide) (by decide))

structure SHARegionGrant (linked : LinkedImage) (s : CPU) : Prop where
  bottom : 480 ≤ (s.reg 2).toNat
  top : (s.reg 2).toNat + 208 ≤ 2^64
  aligned : (s.reg 2).toNat % 16 = 0
  separate : (wholeFrame s).Disjoint (callerImage (shaAddress linked))
  read : ∀ p, (wholeFrame s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (wholeFrame s).Contains p → s.mem.canWrite p 1 = true
  imageFit : (callerImage (shaAddress linked)).Valid
  imageLoaded : ImageLoaded (shaAddress linked) s.mem
  imageRead : s.mem.canRead (shaAddress linked) Crypto.RISCV64.image.size = true
  imageExecutable : s.mem.canExec (shaAddress linked) codeEnd = true
  imageReadOnly : ImageReadOnly (shaAddress linked) s.mem
  tailExecutable : s.mem.canExec (shaAddress linked + BitVec.ofNat 64 codeEnd) 2 = true

theorem permission_canRead {s t : CPU} (permissions : SamePermission s t)
    (eager : KeepsEager s.mem t.mem) (p : Addr) (n : Nat) (granted : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  have allPerm (p : Addr) (n : Nat) :
      t.mem.allPerm (·.r) p n = s.mem.allPerm (·.r) p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm,← permissions p,ih]
  have clean (p : Addr) (n : Nat) (original : s.mem.allNoLazyFree p n = true) :
      t.mem.allNoLazyFree p n = true := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      simp only [Arm64.Memory.allNoLazyFree,Bool.and_eq_true,Bool.not_eq_true'] at original ⊢
      exact ⟨eager p original.1,ih _ original.2⟩
  simp only [Arm64.Memory.canRead,Bool.and_eq_true] at granted ⊢
  exact ⟨(allPerm p n).trans granted.1,clean p n granted.2⟩

theorem permission_canWrite {s t : CPU} (permissions : SamePermission s t) (p : Addr) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,← permissions p]
    congr 1
    exact ih _

theorem sha_geometry (linked : LinkedImage) (s : CPU)
    (lease : SHARegionGrant linked s)
    (image : ImageLoaded (shaAddress linked) (shaEntered linked s).mem) :
    SHAAdmission (shaAddress linked) (shaEntered linked s) := by
  let t := shaEntered linked s
  let sp := (s.reg 2).toNat
  have arch := (s.reg 2).isLt
  have low : 480 ≤ sp := lease.bottom
  have high : sp + 208 ≤ 2^64 := lease.top
  have stack : (t.reg 2).toNat = sp := congrArg BitVec.toNat (sha_stack linked s)
  have inp : (t.reg 10).toNat = sp + 112 := by
    rw [show t.reg 10 = s.reg 2 + 112#64 from sha_input linked s,BitVec.toNat_add]
    change (sp + 112) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have out : (t.reg 11).toNat = sp + 176 := by
    rw [show t.reg 11 = s.reg 2 + 176#64 from sha_output linked s,BitVec.toNat_add]
    change (sp + 176) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have bottom : (entryStack t).toNat = sp - 480 := by
    unfold entryStack
    rw [BitVec.toNat_sub_of_le]
    · rw [stack]
      rfl
    · change 480 ≤ (t.reg 2).toNat
      rwa [stack]
  have frameBottom : (wholeFrame s).base.toNat = sp - 480 := by
    unfold wholeFrame
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · exact low
  have extent (r : Region) (contained : r.base.toNat ≥ sp - 480 ∧ r.base.toNat + r.bytes ≤ sp + 208)
      (p : Addr) (hit : r.Contains p) : (wholeFrame s).Contains p := by
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes at hit
    change (wholeFrame s).base.toNat ≤ p.toNat ∧ p.toNat < (wholeFrame s).base.toNat + 688
    rw [frameBottom]
    omega
  have inLive (p : Addr) : (callerInput t 64).Contains p → (wholeFrame s).Contains p :=
    extent (callerInput t 64) (by simp only [callerInput,inp]; omega) p
  have outLive (p : Addr) : (callerOutput t).Contains p → (wholeFrame s).Contains p :=
    extent (callerOutput t) (by simp only [callerOutput,out]; omega) p
  have stackLive (p : Addr) : (callerStack t).Contains p → (wholeFrame s).Contains p :=
    extent (callerStack t) (by simp only [callerStack,bottom]; omega) p
  have same : SamePermission s t := staged_same_permission linked s
  have eager : KeepsEager s.mem t.mem := by
    change KeepsEager s.mem (staged linked s).mem
    unfold staged
    exact Discv5.Reseed.RISCV64.run_eager _ s
  have align : sp % 16 = 0 := lease.aligned
  refine {
    messageAligned := by rw [inp]; omega
    digestAligned := by rw [out]; omega
    stackAligned := by rwa [stack]
    stackAvailable := by rwa [stack]
    returnAligned := ?_
    inputValid := by change (t.reg 10).toNat + 64 ≤ 2^64; rw [inp]; omega
    outputValid := by change (t.reg 11).toNat + 32 ≤ 2^64; rw [out]; omega
    stackValid := by change (entryStack t).toNat + 480 ≤ 2^64; rw [bottom]; omega
    imageValid := lease.imageFit
    outputInput := ?_
    outputStack := ?_
    outputImage := fun p h => lease.separate p ⟨outLive p h.1,h.2⟩
    stackInput := ?_
    stackImage := fun p h => lease.separate p ⟨stackLive p h.1,h.2⟩
    inputRead := fun p h => permission_canRead same eager p 1 (lease.read p (inLive p h))
    stackRead := fun p h => permission_canRead same eager p 1 (lease.read p (stackLive p h))
    stackWrite := fun p h => (permission_canWrite same p 1).trans (lease.write p (stackLive p h))
    outputWrite := fun p h => (permission_canWrite same p 1).trans (lease.write p (outLive p h))
    pc := rfl
    loaded := image
    imageAligned := by cases linked <;> decide
    imageRead := permission_canRead same eager _ _ lease.imageRead
    textExecute := (Discv5.Reseed.RISCV64.sameExec same _ _).trans lease.imageExecutable
    imageReadOnly := ?_
    fetchTail := (Discv5.Reseed.RISCV64.sameExec same _ _).trans lease.tailExecutable }
  · have link : t.reg 1 = resumePC linked .sha := reg_put _ _ _ _
    rw [link]
    cases linked <;> decide
  · intro p h
    rcases h with ⟨h,q⟩
    change (t.reg 11).toNat ≤ p.toNat ∧ p.toNat < (t.reg 11).toNat + 32 at h
    change (t.reg 10).toNat ≤ p.toNat ∧ p.toNat < (t.reg 10).toNat + 64 at q
    rw [out] at h
    rw [inp] at q
    omega
  · intro p h
    rcases h with ⟨h,q⟩
    change (t.reg 11).toNat ≤ p.toNat ∧ p.toNat < (t.reg 11).toNat + 32 at h
    change (entryStack t).toNat ≤ p.toNat ∧ p.toNat < (entryStack t).toNat + 480 at q
    rw [out] at h
    rw [bottom] at q
    omega
  · intro p h
    rcases h with ⟨h,q⟩
    change (entryStack t).toNat ≤ p.toNat ∧ p.toNat < (entryStack t).toNat + 480 at h
    change (t.reg 10).toNat ≤ p.toNat ∧ p.toNat < (t.reg 10).toNat + 64 at q
    rw [bottom] at h
    rw [inp] at q
    omega
  · intro i bound
    have stable := same (shaAddress linked + BitVec.ofNat 64 i)
    exact stable ▸ lease.imageReadOnly i bound

end Discv5.Random.RISCV64
