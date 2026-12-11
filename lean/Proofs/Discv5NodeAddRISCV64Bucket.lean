import Proofs.Discv5NodeAddRISCV64BucketCheckedReplay
import Proofs.Discv5NodeAddRISCV64BucketEntry

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem bucket_body_grants {p : Placement} {s t : Machine} {base : Address}
    (loans : BucketLoans p s t) {event : Discv5.Bucket.RISCV64.Access}
    (grant : Discv5.Bucket.RISCV64.BodyGranted p (childPC base .bucket) t event) :
    EventGranted p s base event := by
  refine ⟨?_,?_,?_⟩
  · intro a w fetched i fit
    obtain ⟨text, allowed⟩ := grant.2.1 (a,w) fetched i fit
    exact ⟨bucket_code_in (.inl text),allowed⟩
  · intro a w read i fit
    obtain ⟨_, owned, allowed⟩ := grant.2.2.1 a w read
    exact ⟨⟨stack s, by simp [readRegions], bucket_stack_in loans (owned i fit)⟩, allowed i fit⟩
  · intro a w write i fit
    obtain ⟨_, owned, allowed⟩ := grant.2.2.2 a w write
    exact ⟨⟨stack s, by simp [writeRegions], bucket_stack_in loans (owned i fit)⟩, allowed i fit⟩

theorem bucket_distance_grants {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : BucketLoans p s t)
    {event : Discv5.LogDistance.RISCV64.Access}
    (grant : Discv5.Bucket.RISCV64.CalleeGranted p (childPC base .bucket) t event) :
    EventGranted p s base (distanceAccess event) := by
  refine ⟨?_,?_,?_⟩
  · intro a w fetched i fit
    obtain ⟨text, allowed⟩ := grant.2.1 (a,w) fetched i fit
    exact ⟨bucket_code_in (.inr text),allowed⟩
  · intro a w read i fit
    unfold distanceAccess at read
    obtain ⟨addr, data, eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    have zero : i = 0 := by omega
    subst i
    obtain ⟨input, allowed⟩ := grant.2.2 _ data
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      And.intro (bucket_data_read entry loans input) allowed
  · intro _ _ impossible
    cases impossible

def bucketAccesses (events : Discv5.Bucket.RISCV64.Transcript) : List Discv5.Bucket.RISCV64.Access :=
  events.caller ++ (events.callee.map distanceAccess ++ events.resumed)

theorem bucket_run {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (childPC base .bucket))
    (ra : t.regs.get? .x1 = some (resumePC base 128))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (left : t.regs.get? .x10 = some (stateBase p s))
    (right : t.regs.get? .x11 = some (enrBase s))
    (saved : ∀ i < 13, ∃ v, savedGpr t i = some v) :
    ∃ (finish : Machine) (trace : List Discv5.Bucket.RISCV64.Access),
      Replay base (continuation s) t trace finish ∧ Frame p s finish ∧ trace.length ≤ 350 ∧
      finish.regs.get? .PC = some (resumePC base 128) ∧ finish.regs.get? .x2 = some (localStack s).base ∧
      (∀ i < 13, savedGpr finish i = savedGpr t i) ∧
      finish.regs.get? .x10 = some (BitVec.ofNat 64 (Discv5.Bucket.reference
        (Discv5.Bucket.RISCV64.recordedLocal p t) (Discv5.Bucket.RISCV64.recordedCandidate p t))) ∧
      (∀ physical, ¬Discv5.Bucket.RISCV64.OwnsPhysical p t physical →
        finish.mem[physical.toNat]? = t.mem[physical.toNat]?) ∧
      (∀ e ∈ trace, EventGranted p s base e) ∧
      (SafeReplay p s base t trace finish ∧ PeerReplay p s base t trace finish) ∧
      ∃ events, Discv5.Bucket.RISCV64.Entry p t (childPC base .bucket) ∧
        Discv5.Bucket.RISCV64.Completed (childPC base .bucket) t finish events ∧
        trace = bucketAccesses events := by
  have ready := bucket_entry entry frame pc ra sp left right saved
  have verified := RISCV64.discv5_bucket.equal
  obtain ⟨finish, trace, done, bound, _⟩ := verified.termination p t (childPC base .bucket) ready
  have abi := verified.abi p t (childPC base .bucket) finish trace ready done
  have result := verified.reference p t (childPC base .bucket) finish trace ready done
  obtain ⟨bodyGrants, childGrants, outside⟩ := verified.memorySafety p t (childPC base .bucket) finish trace ready done
  have loans := bucket_loans sp left right
  have eqRA : Discv5.LogDistance.RISCV64.link t = resumePC base 128 := by
    simp [Discv5.LogDistance.RISCV64.link,ra]
  obtain ⟨canonical,plan,_,canonicalDone,_,prelude,_,epilogue,_,_,_,_,_⟩ :=
    Discv5.Bucket.RISCV64.run_bucket RISCV64.discv5_log_distance.equal ready
  have planEq := (Discv5.Bucket.RISCV64.complete_unique RISCV64.discv5_log_distance.equal
    ready done canonicalDone).2
  have beforeDepth := bucket_entry_depth t base
  have afterDepth := bucket_resume_depth t base (BitVec.ofNat 64 (Discv5.Bucket.RISCV64.measuredDistance p t))
  rw [← prelude,← planEq] at beforeDepth
  rw [← epilogue,← planEq] at afterDepth
  have completed := done
  obtain ⟨before, after, direct, _, inner, _, resumed, ret⟩ := done
  rw [eqRA] at direct resumed ret
  obtain ⟨safeBefore,peerBefore,beforeFrame,beforeSP⟩ := bucket_checked_replay entry frame sp
    (by decide) direct beforeDepth
    (fun e present => bucket_body_grants loans (bodyGrants e (List.mem_append_left _ present)))
  obtain ⟨safeChild,peerChild,childFrame,childSP⟩ := distance_checked_replay entry beforeFrame beforeSP
    inner.1 (fun e present => bucket_distance_grants entry loans (childGrants e present))
  obtain ⟨safeAfter,peerAfter,_,_⟩ := bucket_checked_replay entry childFrame childSP
    (by decide) resumed afterDepth
    (fun e present => bucket_body_grants loans (bodyGrants e (List.mem_append_right _ present)))
  have executed := safeBefore.append (safeChild.append safeAfter)
  have peers := peerBefore.append (peerChild.append peerAfter)
  have stackBase : (Discv5.Bucket.RISCV64.stack t).base = (stack s).base := by
    change ((t.regs.get? .x2).getD 0) - 112#64 = stackPointer s - 256#64
    rw [sp]
    change stackPointer s - 144#64 - 112#64 = stackPointer s - 256#64
    rw [BitVec.sub_sub]
    rfl
  have outsideParent (physical : Address) (denied : ¬OwnsPhysical p s physical) :
      ¬Discv5.Bucket.RISCV64.OwnsPhysical p t physical := by
    rintro ⟨address, own, aliases⟩
    have lo := own.1
    have hi := own.2
    change (Discv5.Bucket.RISCV64.stack t).base.toNat ≤ address.toNat at lo
    change address.toNat < (Discv5.Bucket.RISCV64.stack t).base.toNat + 112 at hi
    rw [stackBase] at lo hi
    apply denied
    refine ⟨address, ⟨stack s, by simp [writeRegions], lo, ?_⟩, aliases.symm⟩
    change address.toNat < (stack s).base.toNat + 256
    omega
  have metadata : RAMFrame p.ordinary t finish := by
    intro address blocked
    apply outside
    rintro ⟨v, own, eq⟩
    exact blocked (eq.symm ▸ ready.platform.normal v own)
  have ambient : Frame p s finish :=
    ⟨⟨frame.1.1.trans (bucket_kept abi.2.2.2), frame.1.2.trans metadata⟩,
      fun address denied => (outside address (outsideParent address denied)).trans (frame.2 address denied)⟩
  refine ⟨finish, _, executed.replay, ambient, ?_, ret, abi.2.1.trans sp, abi.2.2.1, result, outside, ?_, ⟨executed, peers⟩, trace, ready, completed, rfl⟩
  · simpa [Discv5.Bucket.RISCV64.Transcript.length, Nat.add_assoc] using bound
  · intro event listed
    rcases List.mem_append.mp listed with before | innerOrTail
    · exact bucket_body_grants loans (bodyGrants _ (List.mem_append_left _ before))
    · rcases List.mem_append.mp innerOrTail with nested | resumed
      · obtain ⟨e, member, rfl⟩ := List.mem_map.mp nested
        exact bucket_distance_grants entry loans (childGrants _ member)
      · exact bucket_body_grants loans (bodyGrants _ (List.mem_append_right _ resumed))

end Discv5.NodeAdd.RISCV64
