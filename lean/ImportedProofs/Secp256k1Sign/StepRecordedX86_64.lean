import ImportedProofs.Secp256k1Sign.StepPublicContextX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {K L Q M R : Word → Prop} {v x y z : Cpu} {j : Input}

structure StepTrace where
  checks : List Checkpoint
  clock : List Instr
  seed : Option SeedTrace
  calls : List Word
  status : Word

inductive SeedLog (L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (t : Cpu) (i : Input) : Cpu → List Instr → Option SeedTrace → Prop where
  | reject (failed : i.check.status ≠ 0) : SeedLog L K l A base t i t [] none
  | send {es z v tr y endState} (ok : i.check = .ready es)
      (began : Seeded L l A base t (clockEnd t) z i es)
      (digest : DigestRun l base t z i tr) (queued : LaidOut K l A base t z v i es)
      (events : AtTimers K l A base v y i es)
      (tail : Finished K l A base v.regs.rbx v.regs.r14 i es y endState)
      (ret : Succeeded l A base endState) :
      SeedLog L K l A base t i (success endState) (clockTest ++ clockStores) (some tr)

structure Recorded (P L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t x v : Cpu) (i : Input) (tr : StepTrace) : Prop where
  run : Completed P L K l A base s t x v i
  validation : Inspection l A base s t i tr.checks
  reseed : SeedLog L K l A base t i x tr.clock tr.seed
  issued : CommitLog L K l A base i t x tr.calls
  result : tr.status = v.regs.rax

theorem Completed.record (h : Completed P L K l A base s t x v i)
    (a : Permit P L K l A base s i) :
    ∃ tr, Recorded P L K l A base s t x v i tr := by
  obtain ⟨xs,scan⟩ := h.survey.inspect a
  have child : ∃ ops tr, SeedLog L K l A base t i x ops tr := by
    cases h.body with
    | reject failed => exact ⟨_,_,.reject failed⟩
    | commit ok c =>
      obtain ⟨_,began,q⟩ := c.start
      obtain ⟨tr,r⟩ := Seeded.digest_run began
      exact ⟨_,_,.send ok began r q c.events c.tail c.result⟩
  obtain ⟨clock,tr,call⟩ := child
  exact ⟨⟨xs,clock,tr,commitTargets l base i,v.regs.rax⟩,h,scan,call,h.body.log,rfl⟩

theorem Recorded.bound {tr} (h : Recorded P L K l A base s t x v i tr) :
    tr.checks.length ≤ i.count/16 + 1 ∧ tr.calls.length ≤ i.count/16 + 3 := by
  refine ⟨?_,h.issued.bound⟩
  have check := h.validation
  unfold Inspection at check
  split at check
  · rw [check.2];exact Nat.zero_le _
  · obtain ⟨_,_,_,_,_,fit⟩ := check; exact fit

theorem Recorded.status {tr} (h : Recorded P L K l A base s t x v i tr) :
    tr.status = i.check.status := h.result.trans h.run.exit.result

theorem Permit.record (a : Permit P L K l A base s i) :
    ∃ t x v tr, Recorded P L K l A base s t x v i tr := by
  obtain ⟨t,x,v,done⟩ := a.complete
  obtain ⟨tr,h⟩ := done.record a
  exact ⟨t,x,v,tr,h⟩

end Discv5.Step.X86_64
