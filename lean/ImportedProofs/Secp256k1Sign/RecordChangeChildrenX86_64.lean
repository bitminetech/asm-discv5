import ImportedProofs.Secp256k1Sign.RecordChangeScopeX86_64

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


def CopySafe (c : Copy.X86_64.Grants) (s t : Cpu) (events : List Observation) :=
  Copy.X86_64.Entry c s ∧ Copy.X86_64.Completed s t events ∧ ∀ e ∈ events, Copy.X86_64.Granted c s e

theorem Copied.safe {events} (h : Copied s t events) (entry : Copy.X86_64.Entry c s) :
    CopySafe c s t events :=
  ⟨entry,h.1,(_root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ entry h.1).1⟩

def EditSafe (c : Copy.X86_64.Grants) (s t : Cpu) : UpdateTrace → Prop
  | .inl tr => EntrySet.X86_64.Entry c (toEntry s) ∧ EntrySet.X86_64.Completed (toEntry s) t tr ∧
      ∀ e ∈ tr, EntrySet.X86_64.Granted c (toEntry s) e
  | .inr tr => SetEndpoint.X86_64.Entry c (toEndpoint s) ∧
      SetEndpoint.X86_64.Completed c (toEndpoint s) t tr ∧
      SetEndpoint.X86_64.AllGranted c (toEndpoint s) tr

theorem Updated.safe {snapshot tr}
    (h : Updated c s t w x sk snapshot req tr) (loan : SaveGrant c s) :
    CopySafe c (saveCall s) t snapshot ∧ EditSafe c t w tr := by
  have start := (at_save loan).entry loan
  cases h with
  | entry run _ =>
    have safe := _root_.X86_64.discv5_entry_set.equal.memorySafety _ _ _ _ run.entered.entry run.run
    exact ⟨run.save.1.safe start,run.entered.entry,run.run,safe⟩
  | endpoint _ run _ =>
    have safe := _root_.X86_64.discv5_set_endpoint.equal.memorySafety _ _ _ _ run.entered.entry run.run
    exact ⟨run.save.1.safe start,run.entered.entry,run.run,safe.1⟩

open Discv5.EmitRecord.X86_64 in
def EmitSafe (g : EmitRecord.X86_64.Grants) (s _t : Cpu) (trace : Transcript) :=
    (∀ e ∈ trace.body, BodyGranted g s e) ∧ (∀ e ∈ trace.action.body, NestedActionGranted g s e) ∧
    (∀ e ∈ trace.action.child, NestedZeroGranted g s e) ∧ (∀ e ∈ trace.copy, NestedCopyGranted g s e)

def TailSafe (actual : Nat) (f : Cpu) : TailTrace → Prop
  | .inl events => ∃ c q, CopySafe c q f events
  | .inr tr => ∃ g q v, f = skipRestore v ∧ EmitRecord.X86_64.Entry g actual q ∧
      EmitRecord.X86_64.Completed q v tr ∧ EmitSafe g q v tr

def SignSafe (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (w : Cpu) : Option Report → Prop
  | none => full x req.writes = true
  | some tr => ∃ (a : NestedBuild l base (Change.next x req.writes)) (sc : a.scope = p.provision.scope),
      ∃ y xs, a.key = sk ∧ SignedRun s w x req a capacity used (p.environment a sc) p.tick y tr xs ∧
      Protected p.provision.scope xs

theorem SignedCompletion.safe {f states snapshot tr tail}
    {p : Ticket l base c g s x req sk key live keep buffer actual capacity used}
    (h : SignedCompletion p t w f snapshot states tr tail) :
    SignSafe p w (some tr) ∧ TailSafe actual f tail := by
  obtain ⟨_,a,sc,r,y,xs,secret,_,entry,run,_,last⟩ := h
  refine ⟨⟨a,sc,y,xs,secret,run,sc ▸ protect run.effect⟩,?_⟩
  cases last with
  | rollback failure restored =>
    obtain ⟨_,grant,_⟩ := entry.failed run r.fallback r.assets.failPC failure
    exact ⟨_,_,restored.1.safe ((Recovery.ready grant).entry grant)⟩
  | @publish v trace pub _ _ done =>
    have checked := _root_.X86_64.discv5_emit_record.equal.memorySafety _ _ _ _ _ pub.entry done.1
    exact ⟨_,_,v,rfl,pub.entry,done.1,checked⟩

def ChildrenSafe (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (f : Cpu) (calls : ChildTrace) :=
  ∃ t w, CopySafe c (saveCall s) t calls.snapshot ∧ EditSafe c t w calls.setter ∧
    SignSafe p w calls.signing ∧ TailSafe actual f calls.last

theorem Transaction.safe {f states calls}
    {p : Ticket l base c g s x req sk key live keep buffer actual capacity used}
    (h : Transaction p f states calls) : ChildrenSafe p f calls := by
  obtain ⟨_,t,w,first,rest⟩ := h
  obtain ⟨save,edit⟩ := first.safe p.op.save
  refine ⟨t,w,save,edit,?_⟩
  cases path : calls.signing with
  | some tr =>
    rw [path] at rest
    exact SignedCompletion.safe rest
  | none =>
    rw [path] at rest
    obtain ⟨bad,_,grant,tr,eq,run⟩ := rest
    rw [eq]
    exact ⟨bad,_,_,run.1.safe ((Recovery.ready grant).entry grant)⟩

end Discv5.RecordChange.X86_64
