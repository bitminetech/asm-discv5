import Proofs.Discv5IDVerifyRISCV64HashScope

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Hash.RISCV64 (physicalWritable)
open Crypto.ARM64.Imported (allPerm_true_iff)

private def writeBits (mem : Memory) (writable : Addr → Bool) : Memory :=
  ⟨fun a => (mem.cells a).map fun (permission, byte) =>
    (permission.map (fun p => {p with w := writable a}), byte)⟩

private theorem writeBits_perm (mem : Memory) (writable : Addr → Bool) (a : Addr) :
    (writeBits mem writable).perm a = (mem.perm a).map (fun p => {p with w := writable a}) := by
  cases cell : mem.cells a with
  | none => simp [Arm64.Memory.perm, writeBits, cell]
  | some pair =>
    obtain ⟨opt, byte⟩ := pair
    cases opt <;> simp [Arm64.Memory.perm, writeBits, cell, Arm64.Perm.rwx]

private theorem writeBits_octet (mem : Memory) (writable : Addr → Bool) (a : Addr) :
    (writeBits mem writable).read8 a = mem.read8 a := by
  cases cell : mem.cells a <;> simp [Arm64.Memory.read8, writeBits, cell]

private theorem writeBits_eager (mem : Memory) (writable : Addr → Bool) (a : Addr) :
    (writeBits mem writable).isLazyFree a = mem.isLazyFree a := by
  cases cell : mem.cells a with
  | none => simp [Arm64.Memory.isLazyFree, writeBits, cell]
  | some pair =>
    obtain ⟨opt, byte⟩ := pair
    cases opt <;> simp [Arm64.Memory.isLazyFree, writeBits, cell]

noncomputable def hashCallMemory (outer : TranslatedMemory) (child : CPU) (mem : Memory) : Memory := by
  classical
  exact writeBits mem (fun a => (mem.perm a).w && decide (physicalWritable outer child (outer.backing a)))

/-- The native Hash call receives only its physical write footprint. The logical view
retains every byte, read grant, execute grant, and lazy-free bit. -/
noncomputable def hashCallView (outer : TranslatedMemory) (child s : CPU) : CPU :=
  {s with mem := hashCallMemory outer child s.mem}

theorem hashCallMemory_same_footprint (outer : TranslatedMemory) {s t : CPU} (mem : Memory)
    (sp : s.reg 2 = t.reg 2) (dst : s.reg 12 = t.reg 12) (selector : s.reg 13 = t.reg 13) :
    hashCallMemory outer s mem = hashCallMemory outer t mem := by
  unfold hashCallMemory physicalWritable Discv5.Hash.RISCV64.stackExtent
  rw [sp, dst, selector]

theorem hashCallMemory_octet (outer : TranslatedMemory) (child : CPU) (mem : Memory) (a : Addr) :
    (hashCallMemory outer child mem).read8 a = mem.read8 a :=
  writeBits_octet ..

theorem hashCallMemory_eager (outer : TranslatedMemory) (child : CPU) (mem : Memory) (a : Addr) :
    (hashCallMemory outer child mem).isLazyFree a = mem.isLazyFree a :=
  writeBits_eager ..

private theorem hashCallMemory_r (outer : TranslatedMemory) (child : CPU) (mem : Memory) (a : Addr) :
    ((hashCallMemory outer child mem).perm a).r = (mem.perm a).r := by
  classical
  unfold hashCallMemory
  rw [writeBits_perm]
  cases mem.perm a <;> rfl

private theorem hashCallMemory_x (outer : TranslatedMemory) (child : CPU) (mem : Memory) (a : Addr) :
    ((hashCallMemory outer child mem).perm a).x = (mem.perm a).x := by
  classical
  unfold hashCallMemory
  rw [writeBits_perm]
  cases mem.perm a <;> rfl

private theorem hashCallMemory_w (outer : TranslatedMemory) (child : CPU) (mem : Memory) (a : Addr) :
    ((hashCallMemory outer child mem).perm a).w = true ↔
      (mem.perm a).w = true ∧ physicalWritable outer child (outer.backing a) := by
  classical
  unfold hashCallMemory
  rw [writeBits_perm]
  cases perm : mem.perm a <;> simp [Option.w, Bool.and_eq_true]

theorem hashCallMemory_exec (outer : TranslatedMemory) (child : CPU) (mem : Memory) (a : Addr) (n : Nat) :
    (hashCallMemory outer child mem).canExec a n = mem.canExec a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, hashCallMemory_x]
    exact congrArg (fun rest => (mem.perm a).x && rest) (ih (a + 1#64))

theorem hashCallMemory_read (outer : TranslatedMemory) (child : CPU) (mem : Memory) (a : Addr) (n : Nat) :
    (hashCallMemory outer child mem).canRead a n = mem.canRead a n := by
  have perm (a : Addr) (n : Nat) :
      (hashCallMemory outer child mem).allPerm (·.r) a n = mem.allPerm (·.r) a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, hashCallMemory_r, ih]
  have lazyFree (a : Addr) (n : Nat) :
      (hashCallMemory outer child mem).allNoLazyFree a n = mem.allNoLazyFree a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allNoLazyFree, hashCallMemory_eager, ih]
  simp only [Arm64.Memory.canRead, perm, lazyFree]

theorem hashCallMemory_write {outer : TranslatedMemory} {child : CPU} {mem : Memory} {a : Addr} {n : Nat} :
    (hashCallMemory outer child mem).canWrite a n = true ↔
      mem.canWrite a n = true ∧ ∀ i < n, physicalWritable outer child (outer.backing (a + BitVec.ofNat 64 i)) := by
  simp only [Arm64.Memory.canWrite, allPerm_true_iff, Bool.and_eq_true, hashCallMemory_w, hashCallMemory_x]
  constructor
  · intro granted
    exact ⟨fun i hi => ⟨(granted i hi).1.1, (granted i hi).2⟩, fun i hi => (granted i hi).1.2⟩
  · rintro ⟨writes, within⟩ i hi
    exact ⟨⟨(writes i hi).1, within i hi⟩, (writes i hi).2⟩

open LeanRV64D
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
  (PeerPlatform VirtualState SamePermission VirtualData VirtualRead readView FetchAuthority)

def hashReturnView (initial s : CPU) : CPU :=
  {s with mem := writeBits s.mem (fun a => (initial.mem.perm a).w)}

theorem hashReturnView_permissions {outer : TranslatedMemory} {child initial s : CPU}
    (permissions : SamePermission (hashCallView outer child initial) s) :
    SamePermission initial (hashReturnView initial s) := by
  classical
  intro a
  change initial.mem.perm a = (writeBits s.mem (fun q => (initial.mem.perm q).w)).perm a
  rw [writeBits_perm, ← permissions a]
  change initial.mem.perm a = ((hashCallMemory outer child initial.mem).perm a).map _
  unfold hashCallMemory
  rw [writeBits_perm]
  cases initial.mem.perm a with
  | none => rfl
  | some perm => cases perm; rfl

private theorem recover_read {initial s : CPU} (a : Addr) (n : Nat) :
    (hashReturnView initial s).mem.canRead a n = s.mem.canRead a n := by
  have same (a : Addr) : ((hashReturnView initial s).mem.perm a).r = (s.mem.perm a).r := by
    change ((writeBits s.mem (fun a => (initial.mem.perm a).w)).perm a).r = _
    rw [writeBits_perm]
    cases s.mem.perm a <;> rfl
  have permissions (a : Addr) (n : Nat) :
      (hashReturnView initial s).mem.allPerm (·.r) a n = s.mem.allPerm (·.r) a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, same, ih]
  have eager (a : Addr) (n : Nat) :
      (hashReturnView initial s).mem.allNoLazyFree a n = s.mem.allNoLazyFree a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      change (!((writeBits s.mem _).isLazyFree a) && _) = _
      simp only [Arm64.Memory.allNoLazyFree, writeBits_eager, ih]
  simp only [Arm64.Memory.canRead, permissions, eager]

private theorem recover_exec {initial s : CPU} (a : Addr) (n : Nat) :
    (hashReturnView initial s).mem.canExec a n = s.mem.canExec a n := by
  have same (a : Addr) : ((hashReturnView initial s).mem.perm a).x = (s.mem.perm a).x := by
    change ((writeBits s.mem (fun a => (initial.mem.perm a).w)).perm a).x = _
    rw [writeBits_perm]
    cases s.mem.perm a <;> rfl
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, same]
    exact congrArg (fun rest => (s.mem.perm a).x && rest) (ih (a + 1#64))

private theorem recover_write {outer : TranslatedMemory} {child initial s : CPU} {a : Addr} {n : Nat}
    (permissions : SamePermission (hashCallView outer child initial) s)
    (granted : s.mem.canWrite a n = true) :
    (hashReturnView initial s).mem.canWrite a n = true ∧
      ∀ i < n, physicalWritable outer child (outer.backing (a + BitVec.ofNat 64 i)) := by
  have narrow : (hashCallMemory outer child initial.mem).canWrite a n = true := by
    apply (allPerm_true_iff _ (fun p => p.w && !p.x) a n).mpr
    intro i hi
    rw [show (hashCallMemory outer child initial.mem).perm _ = s.mem.perm _ from permissions _]
    exact (allPerm_true_iff _ (fun p => p.w && !p.x) a n).mp granted i hi
  obtain ⟨original, inside⟩ := hashCallMemory_write.mp narrow
  refine ⟨?_, inside⟩
  apply (allPerm_true_iff _ (fun p => p.w && !p.x) a n).mpr
  intro i hi
  rw [← hashReturnView_permissions permissions]
  exact (allPerm_true_iff _ (fun p => p.w && !p.x) a n).mp original i hi

private theorem hashReturnView_readView (initial s : CPU) (observed : Addr → Prop) :
    readView (hashReturnView initial s).mem observed observed = readView s.mem observed observed := by
  have bytes : (hashReturnView initial s).mem.read8 = s.mem.read8 :=
    funext fun a => writeBits_octet _ _ a
  simp only [readView, bytes]

private theorem narrow_platform_data {outer : TranslatedMemory} {child initial s : CPU} {m : RegisterMachine}
    (rights : SamePermission (hashCallView outer child initial) s)
    (data : VirtualData outer m (hashReturnView initial s)) : VirtualData (hashLayout outer child) m s := by
  refine ⟨data.profile, ?_, ?_⟩
  · intro x delta w ready
    have transferred : (Access.read ((hashReturnView initial s).reg x + delta.signExtend 64) w).permitted
        (hashReturnView initial s).mem = true := by
      simpa only [Access.permitted, recover_read] using ready
    obtain ⟨address, grant⟩ := data.load x delta w transferred
    exact ⟨address, ⟨(hashReturnView_readView initial s outer.observed) ▸ grant.atBacking,
      grant.observedBytes, grant.consecutive⟩⟩
  · intro x delta w ready
    let a := s.reg x + delta.signExtend 64
    change (Access.write a w).permitted s.mem = true at ready
    simp only [Access.permitted, Bool.and_eq_true] at ready
    obtain ⟨writable, within⟩ := recover_write rights ready.2
    have transferred : (Access.write a w).permitted (hashReturnView initial s).mem = true := by
      simp only [Access.permitted, Bool.and_eq_true]
      exact ⟨ready.1, writable⟩
    obtain ⟨address, physical, span⟩ := data.store x delta w transferred
    refine ⟨address, physical, ⟨span.observedBytes, ?_, span.consecutive, span.exclusive⟩⟩
    intro i hi
    exact ⟨span.ownedBytes i hi, span.consecutive i hi ▸ within i hi⟩

/-- Project the original loader's grants into the Hash footprint without changing any
physical data address, mapped read, peer action or native register. -/
theorem hash_call_platform {outer : TranslatedMemory} {ordinary : Addr → Prop}
    {entered : RegisterMachine} {initial child : CPU}
    (platform : PeerPlatform outer ordinary entered initial) :
    PeerPlatform (hashLayout outer child) ordinary entered (hashCallView outer child initial) := by
  refine ⟨platform.native, fun a h => platform.ownsOrdinary a h.1, ?_⟩
  intro m s sys rights ram view
  let lifted := hashReturnView initial s
  have outerView : VirtualState outer m lifted :=
    ⟨⟨view.regs.pc, view.regs.gprs⟩, fun a observed => (view.ram a observed).trans (writeBits_octet _ _ a).symm⟩
  obtain ⟨fetch, data⟩ := platform.ram m lifted sys (hashReturnView_permissions rights) ram outerView
  refine ⟨?_, fun n => narrow_platform_data rights (data n)⟩
  intro a n width aligned allowed
  have read := fetch a n width aligned ((recover_exec a n).trans allowed)
  exact ⟨(hashReturnView_readView initial s outer.observed) ▸ read.atBacking,
    read.observedBytes, read.consecutive⟩

open Discv5.Hash.RISCV64 (hashMessage rawBytes hashReference HashReturn)
open Crypto.ARM64.Imported (memoryBytes32)

theorem hashCallView_message (outer : TranslatedMemory) (child s : CPU) :
    hashMessage (hashCallView outer child s) = hashMessage s := by
  unfold hashMessage rawBytes
  have bytes : (hashCallMemory outer child s.mem).read8 = s.mem.read8 :=
    funext (hashCallMemory_octet outer child s.mem)
  simp only [hashCallView, bytes]
  rfl

theorem hashCallView_reference (outer : TranslatedMemory) (child s : CPU) :
    hashReference (hashCallView outer child s) = hashReference s := by
  unfold hashReference
  change (if s.reg 13 = 0 then Crypto.Reference.sha256 (hashMessage (hashCallView outer child s))
    else Crypto.Reference.keccak256 (hashMessage (hashCallView outer child s))) = _
  rw [hashCallView_message]

theorem hashCallView_permissions {outer : TranslatedMemory} {child a b : CPU}
    (same : SamePermission a b) :
    SamePermission (hashCallView outer child a) (hashCallView outer child b) := by
  classical
  intro p
  change (hashCallMemory outer child a.mem).perm p = (hashCallMemory outer child b.mem).perm p
  unfold hashCallMemory
  rw [writeBits_perm, writeBits_perm, same p]

theorem hashLayout_hashCallView (outer : TranslatedMemory) (child s : CPU) :
    hashLayout outer (hashCallView outer child s) = hashLayout outer s := rfl

theorem hashCallView_project {outer : TranslatedMemory} {child s : CPU} {m : RegisterMachine}
    (view : VirtualState outer m s) : VirtualState (hashLayout outer child) m (hashCallView outer child s) :=
  ⟨⟨view.regs.pc, view.regs.gprs⟩, fun a observed =>
    (view.ram a observed).trans (hashCallMemory_octet outer child s.mem a).symm⟩

theorem hashReturnView_octet (initial out : CPU) (a : Addr) :
    (hashReturnView initial out).mem.read8 a = out.mem.read8 a := writeBits_octet ..

theorem hashReturnView_eager (initial out : CPU) (a : Addr) :
    (hashReturnView initial out).mem.isLazyFree a = out.mem.isLazyFree a := writeBits_eager ..

theorem hashReturnView_lift {outer : TranslatedMemory} {child initial out : CPU} {m : RegisterMachine}
    (view : VirtualState (hashLayout outer child) m out) :
    VirtualState outer m (hashReturnView initial out) :=
  ⟨⟨view.regs.pc, view.regs.gprs⟩, fun a observed =>
    (view.ram a observed).trans (hashReturnView_octet initial out a).symm⟩

theorem hashReturnView_abi {outer : TranslatedMemory} {child out : CPU}
    (run : HashReturn (hashCallView outer child child) out (hashReference (hashCallView outer child child))) :
    HashReturn child (hashReturnView child out) (hashReference child) := by
  have bytes : (hashReturnView child out).mem.read8 = out.mem.read8 :=
    funext (hashReturnView_octet child out)
  rw [hashCallView_reference] at run
  refine ⟨run.returns, run.sp, run.saved, run.status, ?_⟩
  simpa only [memoryBytes32, bytes] using run.digest

noncomputable def scopedHashSchedule {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : Discv5.Hash.RISCV64.LinkedImage) (child : CPU)
    (env : Nat → Option (Discv5.Reseed.RISCV64.PeerWrite layout ordinary)) (tick : Nat) :
    Discv5.Hash.RISCV64.HashSchedule (hashLayout layout child) ordinary linked (hashCallView layout child child) :=
  hashScheduleAt linked (hashCallView layout child child) (fun i => (env i).map (hashPeer child)) tick

end Discv5.IDVerify.RISCV64
