import ImportedProofs.Secp256k1Sign.RecordChangeBothX86_64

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

def editLength : UpdateTrace → Nat
  | .inl tr => tr.length
  | .inr tr => tr.length

def lastLength : TailTrace → Nat
  | .inl tr => tr.length
  | .inr tr => tr.length

def signingLength : Option Report → Nat
  | some tr => tr.steps
  | none => 0

def charged (x : Input) (req : Request) (sk : Vector UInt8 32) (calls : ChildTrace) :=
  localSteps req.endpoint (route x req sk) +
    calls.snapshot.length + editLength calls.setter + signingLength calls.signing + lastLength calls.last

noncomputable def signingBound (l : LinkLayout) (base : Address) (s : Cpu) (x : Input) (req : Request) :=
  budget l {s with rip := base} (Change.next x req.writes)

theorem Updated.bound {snapshot tr}
    (h : Updated c s t w x sk snapshot req tr) :
    snapshot.length = 1548 ∧ editLength tr ≤ 13200 := by
  cases h with
  | entry run limit => exact ⟨run.save.1.2.1,limit.trans (by decide)⟩
  | endpoint _ run limit => exact ⟨run.save.1.2.1,limit⟩

theorem LastCall.bound {y f states tail}
    {r : ReturnResources g s t x req a key live keep buffer actual capacity used}
    (h : LastCall (w := w) r y f states tail) : lastLength tail ≤ 1548 := by
  cases h with
  | rollback _ run => exact run.1.2.1.trans_le (by decide)
  | publish _ _ done => exact done.2.1.trans (by decide)

theorem SignedCompletion.bound {f states snapshot tr tail}
    {p : Ticket l base c g s x req sk key live keep buffer actual capacity used}
    (h : SignedCompletion p t w f snapshot states tr tail) :
    tr.steps ≤ signingBound l base s x req ∧ lastLength tail ≤ 1548 := by
  obtain ⟨_,a,_,_,_,_,_,_,entry,run,_,finish⟩ := h
  have ip := entry.site.pc.trans p.provision.build.address
  have bounded := run.bound
  unfold budget at bounded
  rw [ip] at bounded
  exact ⟨bounded,finish.bound⟩

theorem Transaction.bound {f states calls}
    {p : Ticket l base c g s x req sk key live keep buffer actual capacity used}
    (h : Transaction p f states calls) :
    charged x req sk calls ≤ 16339 + signingBound l base s x req := by
  obtain ⟨_,t,w,start,rest⟩ := h
  obtain ⟨save,edit⟩ := start.bound
  have last : signingLength calls.signing ≤ signingBound l base s x req ∧ lastLength calls.last ≤ 1548 := by
    cases path : calls.signing with
    | none =>
      rw [path] at rest
      obtain ⟨_,_,_,events,eq,run⟩ := rest
      rw [eq]
      exact ⟨Nat.zero_le _,run.1.2.1.trans_le (by decide)⟩
    | some tr =>
      rw [path] at rest
      exact SignedCompletion.bound rest
  have steps := path_bound req.endpoint (route x req sk)
  unfold charged
  omega

end Discv5.RecordChange.X86_64
