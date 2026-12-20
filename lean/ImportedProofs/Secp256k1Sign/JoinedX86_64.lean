import ImportedProofs.Secp256k1Sign.ReportsX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.IDVerify.X86_64.CallerABI (returnPC leave)
open Discv5.IDVerify.X86_64 (digestSetup)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

open Crypto.X86_64 (platformState)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.Secp256k1.Sign.X86_64 (Interleaved instructionBudget)
open Discv5.Hash.X86_64 (instructionBound)

private theorem CopyStage.platform {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {authority : Authority} {piece : Piece}
    {tick next : Nat} {s out : Cpu} (stage : CopyStage env base layout authority piece tick next s out) :
    platformState out = platformState s := by
  obtain ⟨_, _, caller, _, _, _, _, _⟩ := stage.executed
  have setup := scheduled_platform caller
  change platformState (execute piece.setup s) = platformState s at setup
  exact (congrArg platformState stage.result.retained).trans setup

theorem stable {s t : Cpu} (h : platformState t = platformState s) :
    stablePlatform t = stablePlatform s := by
  exact congrArg (fun x => (x.1,x.2.1,x.2.2.2)) h

noncomputable def budget (layout : LinkLayout) (s : Cpu) : Nat :=
  199 + (5 + 25334) + 4 + instructionBudget false .linux (signAddress s.rip layout) + 11

def fullTrace (copies : List InstructionObservation) (layout : LinkLayout) (before prior : Cpu)
    (digest body : List Event) (out : Cpu) :=
  copies ++ linkedTrace (hashCallerTrace layout before ++ digest) ++ linkedTrace (issueTrace layout prior) ++
    linkedTrace body ++ linkedTrace (exitTrace out)

structure Execution {outer : BorrowScope} (env : Environment outer) (layout : LinkLayout)
    (a b : Authority) (sha keccak : Val) (shaWord keccakWord : UInt32)
    (tick : Nat) (s final : Cpu) (trace : List InstructionObservation) : Prop where
  steps : ∃ tf before prior next copies digest child events out,
    CopyReport env layout a tick tf s before copies ∧
    TimedDigest env s.rip layout a sha keccak shaWord keccakWord tf next before prior digest ∧
    LinkedSchedule (family s.rip layout) a env next prior (issueTrace layout prior) child ∧
    Interleaved false .linux (signAddress s.rip layout) b env (bodyTick layout prior next) child events out ∧
    LinkedSchedule (family s.rip layout) a env (bodyTick layout prior next + events.length)
      out (exitTrace out) final ∧ trace = fullTrace copies layout before prior digest events out
  bounded : trace.length ≤ budget layout s
  access : ∀ e ∈ trace, CallAccess outer (InstructionObservation.access e)

variable {layout : LinkLayout} {s prior before : Cpu} {outer : BorrowScope}
    {env : Environment outer} {a b : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {tick td tc te tf : Nat}
    {domain challenge ephemeral : Cpu}
    {c : Nested false .linux (signAddress s.rip layout)} {out : Cpu}
    {next : Nat} {trace events : List Event} {copies : List InstructionObservation}

namespace Prefix
variable (h : Prefix env layout a sha keccak shaWord keccakWord tick td tc te tf
    s domain challenge ephemeral before prior)
include h

theorem platform : platformState prior = platformState s := by
  obtain ⟨_,_,_,_,run,_⟩ := h.hash.run
  have setup := scheduled_platform run
  exact h.hash.abi.2.2.2.trans (setup.trans (h.fourth.platform.trans (h.third.platform.trans
    (h.second.platform.trans h.first.platform))))

theorem complete (call : AtCall env layout s prior before a b sha keccak shaWord keccakWord tf next trace c)
    (loader : SignLoader outer layout s a b) (tail : TailLoader outer layout s a)
    (image : Crypto.X86_64.FieldReplay.loaded (chunks layout) s.rip s)
    (report : CopyReport env layout a tick tf s before copies)
    (run : Scheduled c env (bodyTick layout prior next) events out) :
    ∃ final, Execution env layout a b sha keccak shaWord keccakWord tick s final
      (fullTrace copies layout before prior trace events out) ∧
      Post outer s final ∧ stablePlatform final = stablePlatform s := by
  obtain ⟨final,ret,post⟩ := h.finish call loader tail image run
  have platform := (stable (scheduled_platform ret)).trans (run.2.1.platform.trans
    (stable ((scheduled_platform call.issue).trans h.platform)))
  refine ⟨final,⟨⟨tf,before,prior,next,copies,trace,c.cpu,events,out,report,call.digest,call.issue,?_,ret,rfl⟩,
    ?_,?_⟩,post,platform⟩
  · rw [← call.authority];exact run.1
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,length,_⟩ := report
    obtain ⟨_,_,_,_,_,_,_,_,_,cost,_⟩ := call.digest
    rw [instructionBound,if_pos h.digest_call.sha] at cost
    have signer := run.2.2.2.1
    have exit := exit_bound out
    have issue : (issueTrace layout prior).length = 4 := by
      rw [issueTrace,List.length_append,parent_trace_length,List.length_singleton];rfl
    have hash : (hashCallerTrace layout before).length = 5 := by
      rw [hashCallerTrace,List.length_append,parent_trace_length,List.length_singleton];rfl
    simp only [fullTrace,linkedTrace,List.length_append,List.length_map,issue,hash,budget]
    omega
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,access⟩ := report
    obtain ⟨_,_,_,_,setup,_,_,_,_,_,hash⟩ := call.digest
    apply combined_access _ (linked_trace_access (linked_schedule_access ret loader.rights))
    apply combined_access _ (linked_trace_access run.2.2.2.2)
    apply combined_access _ (linked_trace_access (linked_schedule_access call.issue loader.rights))
    apply combined_access access
    apply linked_trace_access
    intro e hit
    exact (List.mem_append.mp hit).elim (linked_schedule_access setup loader.rights e) (hash e)

end Prefix
end Discv5.IDSign.X86_64
