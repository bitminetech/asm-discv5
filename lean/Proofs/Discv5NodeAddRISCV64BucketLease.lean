import Proofs.Discv5NodeAddRISCV64BucketPrepare
import Equal.Discv5BucketRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem bucket_code_in {base a : Address}
    (code : Discv5.Bucket.RISCV64.InputCode (childPC base .bucket) a) : Text base a := by
  rcases code with direct | nested
  · exact ⟨childCode base .bucket, by simp [codeRegions], direct⟩
  · exact ⟨logCode base, by simp [codeRegions], nested⟩

structure BucketLoans (p : Placement) (s t : Machine) : Prop where
  localId : Discv5.Bucket.RISCV64.localId t = ⟨stateBase p s + 72#64, 32⟩
  candidate : Discv5.Bucket.RISCV64.candidateId t = ⟨enrBase s, 32⟩
  stack : (Discv5.Bucket.RISCV64.stack t).base = (stack s).base

theorem bucket_loans {p : Placement} {s t : Machine}
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (left : t.regs.get? .x10 = some (stateBase p s))
    (right : t.regs.get? .x11 = some (enrBase s)) : BucketLoans p s t := by
  refine ⟨?_,?_,?_⟩
  · simp [Discv5.Bucket.RISCV64.localId, Discv5.LogDistance.RISCV64.pointer, left]
  · simp [Discv5.Bucket.RISCV64.candidateId, Discv5.LogDistance.RISCV64.rightPointer, right]
  · change (t.regs.get? .x2).getD 0 - 112#64 = stackPointer s - 256#64
    rw [sp]
    change stackPointer s - 144#64 - 112#64 = stackPointer s - 256#64
    rw [BitVec.sub_sub]
    rfl

theorem bucket_stack_in {p : Placement} {s t : Machine} {a : Address}
    (loans : BucketLoans p s t) (inside : (Discv5.Bucket.RISCV64.stack t).Contains a) :
    (stack s).Contains a := by
  change (Discv5.Bucket.RISCV64.stack t).base.toNat ≤ a.toNat ∧
    a.toNat < (Discv5.Bucket.RISCV64.stack t).base.toNat + 112 at inside
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 256
  rw [loans.stack] at inside
  omega

theorem bucket_data_in {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : BucketLoans p s t)
    (access : Discv5.Bucket.RISCV64.InputData t a) :
    (stateHeader p s).Contains a ∨ (enrInput s).Contains a := by
  rcases access with localId | candidate
  · rw [loans.localId] at localId
    have valid := entry.readValid (stateHeader p s) (by simp [readRegions])
    change (stateBase p s).toNat + 2096 ≤ 2^64 at valid
    have addr : (stateBase p s + 72#64).toNat = (stateBase p s).toNat + 72 := by
      rw [BitVec.toNat_add]
      change ((stateBase p s).toNat + 72) % 2^64 = _
      rw [Nat.mod_eq_of_lt (by omega)]
    change (stateBase p s + 72#64).toNat ≤ a.toNat ∧ a.toNat < (stateBase p s + 72#64).toNat + 32 at localId
    left
    change (stateBase p s).toNat ≤ a.toNat ∧ a.toNat < (stateBase p s).toNat + 2096
    omega
  · rw [loans.candidate] at candidate
    right
    change (enrBase s).toNat ≤ a.toNat ∧ a.toNat < (enrBase s).toNat + 32 at candidate
    change (enrBase s).toNat ≤ a.toNat ∧ a.toNat < (enrBase s).toNat + 128
    omega

theorem bucket_data_read {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : BucketLoans p s t)
    (data : Discv5.Bucket.RISCV64.InputData t a) : Readable p s a := by
  rcases bucket_data_in entry loans data with context | needle
  · exact ⟨stateHeader p s, by simp [readRegions], context⟩
  · exact ⟨enrInput s, by simp [readRegions], needle⟩

theorem bucket_stack_not_input {p : Placement} {s t : Machine} {base addr : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : BucketLoans p s t)
    (stacked : (Discv5.Bucket.RISCV64.stack t).Contains addr) :
    ¬Discv5.Bucket.RISCV64.InputData t addr := by
  intro same
  rcases bucket_data_in entry loans same with localId | candidate
  · exact entry.stackApart (stateHeader p s) (by simp) addr (bucket_stack_in loans stacked) localId
  · exact entry.stackApart (enrInput s) (by simp) addr (bucket_stack_in loans stacked) candidate

theorem bucket_stack_not_code {p : Placement} {s t : Machine} {base addr : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : BucketLoans p s t)
    (stacked : (Discv5.Bucket.RISCV64.stack t).Contains addr) :
    ¬Discv5.Bucket.RISCV64.InputCode (childPC base .bucket) addr := by
  intro same
  obtain ⟨r, inCode, belongs⟩ := bucket_code_in same
  exact entry.stackApart r (List.mem_append_right _ inCode) addr (bucket_stack_in loans stacked) belongs

theorem bucket_kept {s t : Machine} (child : Discv5.Bucket.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_,child.tags,child.effects,child.cycles,child.nondeterminism⟩
  intro r allowed
  apply child.registers r
  cases r <;> first | rfl | contradiction

theorem bucket_boundary {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (loans : BucketLoans p s t) :
    Discv5.Bucket.RISCV64.Boundary p t (childPC base .bucket) := by
  have stable (u : Machine) (child : Discv5.Bucket.RISCV64.Stable p t u) : Stable p s u :=
    ⟨frame.1.1.trans (bucket_kept child.1), frame.1.2.trans child.2⟩
  have stackRead {a : Address} (inside : (Discv5.Bucket.RISCV64.stack t).Contains a) : Readable p s a :=
    ⟨stack s, by simp [readRegions], bucket_stack_in loans inside⟩
  have stackWrite {a : Address} (inside : (Discv5.Bucket.RISCV64.stack t).Contains a) : Writable p s a :=
    ⟨stack s, by simp [writeRegions], bucket_stack_in loans inside⟩
  have read {a : Address} (access : Discv5.Bucket.RISCV64.InputData t a ∨ (Discv5.Bucket.RISCV64.stack t).Contains a) :
      Readable p s a := access.elim (bucket_data_read entry loans) stackRead
  refine {
    user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
    profile := fun u child => entry.platform.profile u (stable u child).1
    fetchRam := ?_
    idsRam := ?_
    stackReadRam := fun u child a span align => entry.platform.readRAM u (stable u child) a 8 (.inr (.inr rfl))
      (fun j hj => stackRead (span j hj)) align
    stackWriteRam := ?_
    readAddress := fun u child a access => entry.platform.addressUnmasked u (stable u child) a (read access)
    dataProfile := by
      intro u child
      obtain ⟨status,mode,atStatus,mprv,translation⟩ := entry.platform.dataProfile u (stable u child)
      exact ⟨status,mode,atStatus,mprv,translation⟩
    execGrant := fun a access => (entry.platform.execGrant a (bucket_code_in access)).1
    readGrant := fun a access => (entry.platform.readGrant a (read access)).1
    writeGrant := fun a inside => (entry.platform.writeGrant a (stackWrite inside)).1
    normal := fun a inside => (entry.platform.writeGrant a (stackWrite inside)).2
    contiguous := fun a span align => entry.platform.writeContiguous a 8 (.inr rfl)
      (fun j hj => stackWrite (span j hj)) align
    disjoint := ?_
    distinct := ?_
  }
  · intro u child a w width granule
    exact entry.platform.fetchRAM u (stable u child) a w width (fun j hj =>
      bucket_code_in (granule.elim (fun caller => .inl (caller j hj)) (fun callee => .inr (callee j hj))))
  · intro u child a data
    have span : SpanOf (Readable p s) a 1 := by
      intro j hj
      have eq : j = 0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using bucket_data_read entry loans data
    exact entry.platform.readRAM u (stable u child) a 1 (.inl rfl) span (Nat.mod_one _)
  · intro u child a span align
    have ram := entry.platform.writeRAM u (stable u child) a 8 (.inr (.inr rfl))
      (fun j hj => stackWrite (span j hj)) align
    exact ⟨ram.trans, ram.permit, ram.data, ram.unmasked, ram.mstatus, ram.user, ram.translationMode⟩
  · intro a b access written alias
    rcases access with code | data
    · exact entry.platform.codeSeparate b a (stackWrite written) (bucket_code_in code) alias.symm
    · have distinct : b ≠ a := fun equal => bucket_stack_not_input entry loans (equal ▸ written) data
      exact entry.platform.backingSeparate b a distinct (stackWrite written) (.inl (read (.inl data))) alias.symm
  · intro a b left right alias
    apply Classical.byContradiction
    intro neq
    exact entry.platform.backingSeparate a b neq (stackWrite left) (.inr (stackWrite right)) alias

end Discv5.NodeAdd.RISCV64
