import ImportedProofs.Secp256k1Sign.RecordChangeReceiptX86_64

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

abbrev TailTrace := Sum (List Observation) Transcript

structure ReturnResources (emitGrant : EmitRecord.X86_64.Grants) (s t : Cpu) (x : Input) (req : Request)
    (a : NestedBuild l base (Change.next x req.writes)) (key : Fn)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  snapshot : List Observation
  save : Saved s t snapshot
  first : Retained live s.mem.read t.mem.read
  span : covers live buffer capacity
  original : StateInput (byteView s.mem) (rootPtr s) x a.key
  val : key.val = ofBytesBE a.key.toList
  backup : Address → Prop
  stack : Address → Prop
  copyGrant : Copy.X86_64.Grants
  fullLoan : StackLoan copyGrant s backup
  partLoan : StackLoan copyGrant s stack
  saved : covers backup buffer capacity
  prior : ∀ j < 24 + used, j < 16 ∨ 24 ≤ j → stack (buffer + BitVec.ofNat 64 j)
  sub : ∀ q, backup q → keep q
  fallback : Recovery.Fallback copyGrant s live keep
  assets : OutputAssets emitGrant s live keep stack buffer actual capacity used

variable {alt : Fn}
    {r : ReturnResources g s t x req a key live keep buffer actual capacity used}
    {d : ReturnResources g u z x req b alt more also buffer actual capacity used}

inductive LastCall (r : ReturnResources g s t x req a key live keep buffer actual capacity used)
    {w : Cpu} (y : Cpu) : Cpu → Journey Cpu → TailTrace → Prop where
  | rollback {v tr}
      (failure : route x req a.key = .failed)
      (run : Recovery.Restored s.rip (unbuild (execute RecordBuild.X86_64.leave y)) v tr) :
      LastCall (w := w) r y v
        (journey s t w (execute RecordBuild.X86_64.leave y) (unbuild (execute RecordBuild.X86_64.leave y)) s v req.endpoint) (.inl tr)
  | publish {v tr} {pub : Publication g actual (publishCall y)}
      (ok : route x req a.key = .published)
      (issued : Issued g actual s (publishCall y) x req a.key key buffer used pub)
      (run : pub.Done v tr) :
      LastCall (w := w) r y (skipRestore v)
        (journey s t w (execute RecordBuild.X86_64.leave y) s v (skipRestore v) req.endpoint) (.inr tr)

def Settled (r : ReturnResources g s t x req a key live keep buffer actual capacity used)
    (w y v : Cpu) (states : Journey Cpu) (tail : TailTrace) :=
  LastCall (w := w) r y v states tail ∧ Receipt s v states x req a.key key buffer capacity used

theorem AtBuild.reverted {e : a.Environment} {tick y tr xs events}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (res : ReturnResources g s t x req a key live keep buffer actual capacity used)
    (failure : route x req a.key = .failed)
    (restored : Recovery.Restored s.rip (unbuild (execute RecordBuild.X86_64.leave y)) v events) :
    let q := execute RecordBuild.X86_64.leave y
    Settled res w y v (journey s t w q (unbuild q) s v req.endpoint) (.inl events) := by
  obtain ⟨post,valid⟩ := h.rolled run res.fullLoan res.sub res.save res.fallback
    res.assets.failPC failure res.val restored
  exact ⟨.rollback failure restored,post.receipt valid res.original res.val res.assets.room
    res.first res.span res.saved⟩

end Discv5.RecordChange.X86_64
