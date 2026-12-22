import ImportedProofs.Secp256k1Sign.StepSeed
import Equal.Discv5ReseedARM64

namespace Discv5.Step.ARM64

open Discv5.Reseed.ARM64
open AES128GHASH.RV64 (octets)
open Discv5.IDSign (digest_octets)

set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

open Arm64

theorem seed_run {base target branch s out trace} {c : Input}
    (entry : Entry base target branch s) (done : Completed base target branch s out trace)
    (input : SeedInput s.mem (keyAddress s) (s.readReg64 .x1) c) :
    octets out.mem (keyAddress s) 32 = (Reseed.reference c.key c.tick.entropy).toList := by
  have h := _root_.ARM64.discv5_reseed.equal.reference.2 _ _ _ _ _ _ entry done
  have k : initialKey s = c.key := input.key.vector
  have e : initialEntropy s = c.tick.entropy := input.entropy.vector
  rw [keyResult,k,e] at h
  exact digest_octets h

open Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess)

namespace Reseeding

variable {base target : BitVec 64} {branch : BitVec 32} {s t : State} {a b : Input}

structure Return (base target : BitVec 64) (branch : BitVec 32) (s out : State)
    (a : Input) (tr : List InstructionObservation) : Prop where
  ran : Completed base target branch s out tr
  running : out.status = .Running
  pc : out.pc = s.readReg64 .x30
  abi : ModeledCPUABI s out
  frame : ∀ p, ¬ (stackRegion s).Contains p → ¬ (keyRegion s).Contains p → out.mem.cells p = s.mem.cells p
  trace : AuditedTrace (wrapper base branch) s tr out
  access : ∀ event ∈ tr, CallAccess (reseedScope base target s) (observedAccessEvent event)
  digest : octets out.mem (keyAddress s) 32 = (Reseed.reference a.key a.tick.entropy).toList
  length : tr.length = stepsRequired

theorem run (h : Entry base target branch s)
    (input : SeedInput s.mem (keyAddress s) (s.readReg64 .x1) a) :
    ∃ tr out, Return base target branch s out a tr := by
  have eq := _root_.ARM64.discv5_reseed.equal
  obtain ⟨out,tr,done,live,pc⟩ := eq.termination.1 _ _ _ _ h
  obtain ⟨frame,trace,loan⟩ := eq.memorySafety _ _ _ _ _ _ h done
  obtain ⟨child,valid,shape⟩ := done.result h
  exact ⟨tr,out,done,live,pc,(eq.abi _ _ _ _ _ _ h done).2,frame,trace,loan,seed_run h done input,
    (congrArg List.length shape).trans (combinedTrace_length valid)⟩

theorem pair (h : Entry base target branch s) (k : Entry base target branch t)
    (left : SeedInput s.mem (keyAddress s) (s.readReg64 .x1) a)
    (right : SeedInput t.mem (keyAddress t) (t.readReg64 .x1) b)
    (pub : PublicEntry s t) :
    ∃ tr u v, Return base target branch s u a tr ∧ Return base target branch t v b tr := by
  obtain ⟨tr,u,f⟩ := run h left
  obtain ⟨other,v,g⟩ := run k right
  have same := _root_.ARM64.discv5_reseed.equal.publicTrace _ _ _ _ _ _ _ _ _ h k pub f.ran g.ran
  exact ⟨tr,u,v,f,same.symm ▸ g⟩

end Reseeding

end Discv5.Step.ARM64
