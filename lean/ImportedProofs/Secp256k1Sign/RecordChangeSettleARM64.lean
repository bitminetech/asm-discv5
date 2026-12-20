import ImportedProofs.Secp256k1Sign.RecordChangeReceiptARM64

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

abbrev TailTrace := Sum (List Observation) Transcript

structure ReturnResources (s t : State) (x : Input) (req : Request)
    (a : NestedBuild l base (Change.next x req.writes)) (key : Fn)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  snapshot : List Observation
  save : Saved s t snapshot
  first : Retained live s.mem.read8 t.mem.read8
  span : covers live buffer capacity
  original : StateInput s.mem (rootPtr s) x a.key
  val : key.val = ofBytesBE a.key.toList
  backup : Address → Prop
  stack : Address → Prop
  fullLoan : StackLoan s backup
  partLoan : StackLoan s stack
  saved : covers backup buffer capacity
  prior : ∀ j < 24 + used, j < 16 ∨ 24 ≤ j → stack (buffer + BitVec.ofNat 64 j)
  sub : ∀ q, backup q → keep q
  fallback : RecoverySpace s a live keep
  assets : OutputAssets s live keep stack buffer actual capacity used
  regions : ∀ q, assets.access q → reborrow a q

variable {alt : Fn}
    {r : ReturnResources s t x req a key live keep buffer actual capacity used}
    {d : ReturnResources u z x req b alt more also buffer actual capacity used}

inductive LastCall (r : ReturnResources s t x req a key live keep buffer actual capacity used)
    {w : State} (y : State) : State → Journey State → TailTrace → Prop where
  | rollback {v tr}
      (failure : route x req a.key = .failed)
      (run : Recovery.Restored s.pc (unbuild (runDecoded RecordBuild.ARM64.leave y)) v tr) :
      LastCall (w := w) r y v
        (journey s t w (runDecoded RecordBuild.ARM64.leave y) (unbuild (runDecoded RecordBuild.ARM64.leave y)) s v req.endpoint) (.inl tr)
  | publish {v tr} {pub : Publication actual (publishCall y)}
      (ok : route x req a.key = .published)
      (issued : Issued actual s (publishCall y) x req a.key key buffer used pub)
      (run : pub.Done v tr) :
      LastCall (w := w) r y (skipRestore v)
        (journey s t w (runDecoded RecordBuild.ARM64.leave y) s v (skipRestore v) req.endpoint) (.inr tr)

def Settled (r : ReturnResources s t x req a key live keep buffer actual capacity used)
    (w y v : State) (states : Journey State) (tail : TailTrace) :=
  LastCall (w := w) r y v states tail ∧ Receipt s v states x req a.key key buffer capacity used

theorem AtBuild.reverted {e : a.Environment} {tick y tr xs events}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (res : ReturnResources s t x req a key live keep buffer actual capacity used)
    (failure : route x req a.key = .failed)
    (restored : Recovery.Restored s.pc (unbuild (runDecoded RecordBuild.ARM64.leave y)) v events) :
    let q := runDecoded RecordBuild.ARM64.leave y
    Settled res w y v (journey s t w q (unbuild q) s v req.endpoint) (.inl events) := by
  obtain ⟨post,valid⟩ := h.rolled run res.fullLoan res.sub res.save res.fallback
    failure res.val restored
  exact ⟨.rollback failure restored,post.receipt valid res.original res.val res.assets.room
    res.first res.span res.saved⟩

end Discv5.RecordChange.ARM64
