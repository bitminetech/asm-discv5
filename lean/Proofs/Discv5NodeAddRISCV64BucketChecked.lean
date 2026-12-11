import Proofs.Discv5NodeAddRISCV64Bucket
import Proofs.Discv5NodeAddRISCV64Search

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr node_agrees)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def bucketValue (p : Placement) (s : Machine) (enr : EthLib.Networking.Enr.Enr) : Address :=
  BitVec.ofNat 64 (Discv5.Bucket.reference (tableView p s).localId (decodedRecord p s enr).id)

theorem bucket_registers {p : Placement} {s t : Machine} {base : Address} :
    let v := bucketEntered p s t base
    v.regs.get? .x10 = some (stateBase p s) ∧ v.regs.get? .x11 = some (enrBase s) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x26 → v.regs.get? r = t.regs.get? r) := by
  refine ⟨?_,?_,?_⟩
  · unfold bucketEntered entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put (put t .nextPC _) .x10 _) .PC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold bucketEntered entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put (put _ .nextPC _) .x11 _) .PC _).regs.get? .x11 = _
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl <;> unfold bucketEntered entered <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

def BucketCallTrace (p : Placement) (s t u : Machine) (base : Address)
    (events : Discv5.Bucket.RISCV64.Transcript) : Prop :=
  StackFrame p s t ∧ t.regs.get? .x10 = some (stateBase p s) ∧
  t.regs.get? .x11 = some (enrBase s) ∧ t.regs.get? .x2 = some (localStack s).base ∧
  t.regs.get? .x1 = some (resumePC base 128) ∧ Discv5.Bucket.RISCV64.Entry p t (childPC base .bucket) ∧
  Discv5.Bucket.RISCV64.Completed (childPC base .bucket) t u events

theorem bucket_checked {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (pc : t.regs.get? .PC = some (base + 122#64)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 353 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (resumePC base 128) ∧ u.regs.get? .x10 = some (bucketValue p s enr) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ child events, BucketCallTrace p s child u base events ∧
        trace = bucketPrepareTrace base (scratchBase s) ++ bucketAccesses events := by
  let v := bucketEntered p s t base
  obtain ⟨⟨_,⟨prep,peer⟩,prepLen,prepExact⟩,frame,atChild,ra,mem⟩ := bucket_prepared entry ready.frame pc ready.context ready.enr ready.stack
  obtain ⟨left,right,fixed⟩ := bucket_registers (p := p) (s := s) (t := t) (base := base)
  have sp := (fixed .x2 (by simp)).trans ready.stack
  have enteredPresent : SavedPresence v :=
    ((ready.present.step _ _ _ _).step _ _ _ _).enter _ .bucket 128
  obtain ⟨u,trace,run,post,bound,ret,stackReg,saved,result,outside,_,cert,events,childEntry,completed,exactTrace⟩ :=
    bucket_run entry frame atChild ra sp left right enteredPresent
  have stackBase : (Discv5.Bucket.RISCV64.stack v).base = (stack s).base := by
    change ((v.regs.get? .x2).getD 0) - 112#64 = stackPointer s - 256#64
    rw [sp]
    change stackPointer s - 144#64 - 112#64 = stackPointer s - 256#64
    rw [BitVec.sub_sub]
    rfl
  have original : view p v = view p t := by unfold view; rw [mem]
  have localEq : Discv5.Bucket.RISCV64.recordedLocal p v = (tableView p s).localId := by
    unfold Discv5.Bucket.RISCV64.recordedLocal Discv5.Bucket.RISCV64.localId Discv5.LogDistance.RISCV64.pointer
    rw [left,original]
    change Discv5.LogDistance.RISCV64.readNodeId (view p t) (stateBase p s + 72#64) =
      Discv5.LogDistance.RISCV64.readNodeId (view p s) (stateBase p s + 72#64)
    apply node_agrees
    intro i fit
    unfold Discv5.LogDistance.RISCV64.idByte
    rw [BitVec.add_assoc]
    change (view p t).byteAt ((stateHeader p s).base + (BitVec.ofNat 64 72 + BitVec.ofNat 64 i)) = _
    rw [← BitVec.ofNat_add]
    have inside := offset_in_region (entry.readValid (stateHeader p s) (by simp [readRegions]))
      (show 72 + i < 2096 by omega)
    exact ready.stackOnly.byte entry ⟨stateHeader p s,by simp [readRegions],inside⟩
      (fun own => entry.stackApart (stateHeader p s) (by simp) _ own inside)
  have candidateEq : Discv5.Bucket.RISCV64.recordedCandidate p v = (decodedRecord p s enr).id := by
    unfold Discv5.Bucket.RISCV64.recordedCandidate Discv5.Bucket.RISCV64.candidateId Discv5.LogDistance.RISCV64.rightPointer
    rw [right,original]
    change Discv5.LogDistance.RISCV64.readNodeId (view p t) (enrBase s) =
      Discv5.LogDistance.RISCV64.readNodeId (view p s) (enrBase s)
    exact node_agrees (fun j fit => ready.stackOnly.enrByte entry (by omega))
  rw [localEq,candidateEq] at result
  have rootOutside : StackFrame p s u := by
    intro physical denied
    apply (outside physical ?_).trans (by rw [mem]; exact ready.stackOnly physical denied)
    rintro ⟨a,inside,alias⟩
    change (Discv5.Bucket.RISCV64.stack v).base.toNat ≤ a.toNat ∧
      a.toNat < (Discv5.Bucket.RISCV64.stack v).base.toNat + 112 at inside
    rw [stackBase] at inside
    apply denied
    refine ⟨a,?_ ,alias.symm⟩
    change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 256
    omega
  have priorSaved : SavedImage p s v := fun i fit => by rw [original]; exact ready.saved i fit
  have savedImage := saved_after_nested_stack entry stackBase priorSaved outside
  have endpoint : readEndpoint (view p u) (endpointBuffer s).base = (EndpointResult p s).2 := by
    rw [endpoint_after_nested_stack entry stackBase outside,original]
    exact ready.endpoint
  have present : SavedPresence u := fun i fit => by rw [saved i fit]; exact enteredPresent i fit
  refine ⟨u,_,prep.replay.append run,?_,⟨post,rootOutside,savedImage,present,stackReg,
    (saved 2 (by decide)).trans ((fixed .x9 (by simp)).trans ready.enr),
    (saved 3 (by decide)).trans ((fixed .x18 (by simp)).trans ready.record),
    (saved 11 (by decide)).trans ((fixed .x26 (by simp)).trans ready.context),endpoint⟩,ret,result,⟨prep.append cert.1,peer.append cert.2⟩,v,events,?_,?_⟩
  · rw [List.length_append,prepLen]
    omega
  · exact ⟨fun address denied => by rw [mem]; exact ready.stackOnly address denied,
      left,right,sp,ra,childEntry,completed⟩
  · rw [prepExact,exactTrace]

end Discv5.NodeAdd.RISCV64
