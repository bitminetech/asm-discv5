import Equal.Discv5RecordChangeX86_64
import ImportedProofs.Secp256k1Sign.StepPacketResumeX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}



variable {u z v : Cpu} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.X86_64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop} {g : EmitRecord.X86_64.Grants}

open Discv5.Copy.X86_64 (Observation)
open Discv5.EmitRecord.X86_64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)
variable {c : Copy.X86_64.Grants}

variable {other : Vector UInt8 32} {k : Copy.X86_64.Grants}


variable {p : Ticket l base c g s x req sk key live keep buffer actual capacity used}

/-- The retained Step byte is covered by each of the three transaction paths. -/
structure StepByte (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (q : Address) : Prop where
  saved : live q
  recovery : p.provision.backup q
  publish : p.provision.stack q

theorem Updated.step_frame {snapshot tr} (assets : SetterAssets c s x req sk live keep)
    (h : Updated c s t w x sk snapshot req tr)
    {q : Address} (loan : StepByte p q) :
    t.mem.read q = s.mem.read q ∧ (afterSetter req.endpoint w).mem.read q = t.mem.read q := by
  have start : Saved s t snapshot := by
    cases h with
    | entry run _ => exact run.save
    | endpoint _ run _ => exact run.save
  obtain ⟨_,prior⟩ := p.op.start start
  have frames : Retained keep t.mem.read w.mem.read ∧
      Started s t w x req sk ∧ (afterSetter req.endpoint w).mem = w.mem ∧
      canonical (s.rip + 72) = true ∧ SetterReturn s.rip req.endpoint t w := by
    have normal := p.fallback.normal
    cases h with
    | @entry e tr run _ =>
      change Recovery.EntryFallback c s x e sk live keep at assets
      have a := assets.openCall
      exact ⟨run.frame a p.fallback.push assets.apart,run.started a normal,
        (run.launch a normal p.fallback.target p.fallback.build).2.1,a.fall,run.returned⟩
    | @endpoint req tr kind run _ =>
      have loan : Recovery.EndpointFallback c s x req sk live keep := by
        cases req <;> first | exact assets | contradiction
      have a := loan.openCall
      have frame := run.frame a p.fallback.push loan.apart
      refine ⟨frame,run.started a normal,?_⟩
      rw [kind]
      exact ⟨(run.launch a normal p.fallback.target p.fallback.build).2.1,a.fall,run.returned⟩
  refine ⟨prior q loan.saved,?_⟩
  rw [frames.2.2.1]
  exact frames.1 _ (p.fallback.retained q loan.saved)

theorem SignedCompletion.step_frame {f states snapshot tr tail}
    (h : SignedCompletion p t w f snapshot states tr tail)
    {q : Address} (loan : StepByte p q) : f.mem.read q = t.mem.read q := by
  obtain ⟨_,a,sc,r,y,xs,secret,_,entry,run,_,last⟩ := h
  subst sk
  cases last with
  | rollback bad restored =>
    obtain ⟨failed,grant,stable⟩ := entry.failed run r.fallback r.assets.failPC bad
    have kept := (Recovery.Restored.retains failed grant restored p.provision.fullLoan.off p.provision.fullLoan.push).2
    exact (kept _ loan.recovery).trans (stable _ (p.fallback.retained _ loan.saved))
  | @publish v events pub ok issued done =>
    obtain ⟨_,_,prior,off⟩ := entry.issue run p.provision.assets ok p.val
    exact (issued.retains done off p.provision.assets.back prior).2 _ loan.publish

theorem Transaction.step_frame {f states calls}
    (assets : SetterAssets c s x req sk live keep) (h : Transaction p f states calls)
    {q : Address} (loan : StepByte p q) : f.mem.read q = s.mem.read q := by
  obtain ⟨_,t,w,start,rest⟩ := h
  obtain ⟨first,second⟩ := start.step_frame assets loan
  cases path : calls.signing with
  | some tr =>
    rw [path] at rest
    exact (SignedCompletion.step_frame rest loan).trans first
  | none =>
    rw [path] at rest
    obtain ⟨bad,_,grant,_,_,run⟩ := rest
    have kept := (Recovery.Restored.retains (start.failed assets bad) grant run
      p.provision.fullLoan.off p.provision.fullLoan.push).2
    exact (kept _ loan.recovery).trans (second.trans first)

end Discv5.RecordChange.X86_64
