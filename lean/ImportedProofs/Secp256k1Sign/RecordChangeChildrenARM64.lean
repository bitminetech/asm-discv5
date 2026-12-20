import ImportedProofs.Secp256k1Sign.RecordChangeScopeARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.ARM64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop}

open Discv5.Copy.ARM64 (Observation)
open Discv5.EmitRecord.ARM64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)

variable {other : Vector UInt8 32}


def CopySafe (s t : State) (events : List Observation) :=
  Copy.ARM64.Entry s ∧ Copy.ARM64.Completed s t events ∧ ∀ e ∈ events, Copy.ARM64.Granted s e

theorem Copied.safe {events} (h : Copied s t events) (entry : Copy.ARM64.Entry s) :
    CopySafe s t events :=
  ⟨entry,h.1,(_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ entry h.1).1⟩

def EditSafe (s t : State) : UpdateTrace → Prop
  | .inl tr => EntrySet.ARM64.Entry (toEntry s) ∧ EntrySet.ARM64.Completed (toEntry s) t tr ∧
      ∀ e ∈ tr, EntrySet.ARM64.Granted (toEntry s) e
  | .inr tr => SetEndpoint.ARM64.Entry (toEndpoint s) ∧
      SetEndpoint.ARM64.Completed (toEndpoint s) t tr ∧
      SetEndpoint.ARM64.AllDirect (toEndpoint s) tr ∧ SetEndpoint.ARM64.AllNested (toEndpoint s) tr

theorem Updated.safe {snapshot tr}
    (h : Updated s t w x sk snapshot req tr) (loan : SaveGrant s) :
    CopySafe (saveCall s) t snapshot ∧ EditSafe t w tr := by
  have start := (at_save loan).entry loan
  cases h with
  | entry run _ =>
    have safe := _root_.ARM64.discv5_entry_set.equal.memorySafety _ _ _ run.entered.entry run.run
    exact ⟨run.save.1.safe start,run.entered.entry,run.run,safe.1⟩
  | endpoint _ run _ =>
    have safe := _root_.ARM64.discv5_set_endpoint.equal.memorySafety _ _ _ run.entered.entry run.run
    exact ⟨run.save.1.safe start,run.entered.entry,run.run,safe.1,safe.2.1⟩

open Discv5.EmitRecord.ARM64 in
def EmitSafe (s t : State) (trace : Transcript) :=
    (∀ e ∈ trace.body, BodyGranted s e) ∧
    (∀ e ∈ trace.action.body, s.mem.canExec e.pc 4 = true ∧ span (actionCode s) e.pc 4 ∧
      (∀ a w, e.read = some (a,w) → span (actionStack s) a w ∨
        span (Discv5.Action.ARM64.scratchLoan s) a w ∨ span (Discv5.Action.ARM64.loan s) a w) ∧
      (∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧
        (span (actionStack s) a w ∨ span (Discv5.Action.ARM64.loan s) a w))) ∧
    (∀ e ∈ trace.action.child, s.mem.canExec e.pc 4 = true ∧ span (zeroCode s) e.pc 4 ∧
      ∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧ span (Discv5.Action.ARM64.loan s) a w) ∧
    (∀ e ∈ trace.copy, span (copyCode s) e.pc 4 ∧ s.mem.canExec e.pc 4 = true ∧
      (∀ a w, e.read = some (a,w) → span (EmitRecord.ARM64.input s) a w ∧ s.mem.canRead a w = true) ∧
      (∀ a w, e.write = some (a,w) → span (actionBytes s) a w ∧ s.mem.canWrite a w = true)) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

def TailSafe (actual : Nat) (f : State) : TailTrace → Prop
  | .inl events => ∃ q, CopySafe q f events
  | .inr tr => ∃ q v, f = skipRestore v ∧ EmitRecord.ARM64.Entry actual q ∧
      EmitRecord.ARM64.Completed q v tr ∧ EmitSafe q v tr

def SignSafe (p : Ticket l base s x req sk key live keep buffer actual capacity used)
    (w : State) : Option Report → Prop
  | none => full x req.writes = true
  | some tr => ∃ (a : NestedBuild l base (Change.next x req.writes)) (sc : a.scope = p.provision.scope),
      ∃ y xs, a.key = sk ∧ SignedRun s w x req a capacity used (p.environment a sc) p.tick y tr xs ∧
      Protected p.provision.scope xs

theorem SignedCompletion.safe {f states snapshot tr tail}
    {p : Ticket l base s x req sk key live keep buffer actual capacity used}
    (h : SignedCompletion p t w f snapshot states tr tail) :
    SignSafe p w (some tr) ∧ TailSafe actual f tail := by
  obtain ⟨_,a,sc,r,y,xs,secret,_,entry,run,_,last⟩ := h
  refine ⟨⟨a,sc,y,xs,secret,run,sc ▸ protect run.effect⟩,?_⟩
  cases last with
  | rollback failure restored =>
    obtain ⟨_,_,grant,_⟩ := entry.failed run r.fallback failure
    exact ⟨_,restored.1.safe ((Recovery.ready grant).entry grant)⟩
  | @publish v trace pub _ _ done =>
    have checked := _root_.ARM64.discv5_emit_record.equal.memorySafety _ _ _ _ pub.entry done.1
    exact ⟨_,v,rfl,pub.entry,done.1,checked⟩

def ChildrenSafe (p : Ticket l base s x req sk key live keep buffer actual capacity used)
    (f : State) (calls : ChildTrace) :=
  ∃ t w, CopySafe (saveCall s) t calls.snapshot ∧ EditSafe t w calls.setter ∧
    SignSafe p w calls.signing ∧ TailSafe actual f calls.last

theorem Transaction.safe {f states calls}
    {p : Ticket l base s x req sk key live keep buffer actual capacity used}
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
    exact ⟨bad,_,run.1.safe ((Recovery.ready grant).entry grant)⟩

end Discv5.RecordChange.ARM64
