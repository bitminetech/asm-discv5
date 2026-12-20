import ImportedProofs.Secp256k1Sign.RecordChangeSettleX86_64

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

theorem AtBuild.settle_pair {ea : a.Environment} {eb : b.Environment}
    {ta tb y y' tr xs ys}
    (first : AtBuild s t w x req a live keep) (second : AtBuild u z v x req b more also)
    (one : SignedRun s w x req a capacity used ea ta y tr xs)
    (two : SignedRun u v x req b capacity used eb tb y' tr ys)
    (r : ReturnResources g s t x req a key live keep buffer actual capacity used)
    (d : ReturnResources g u z x req b alt more also buffer actual capacity used)
    (eq : SameCall s u) (release : Release x req a.key b.key) :
    ∃ f g left right tail, Settled r w y f left tail ∧ Settled d v y' g right tail := by
  have split : route x req a.key = .failed ∨ route x req a.key = .published := by
    rw [route,first.reach.data.room]
    simp only [Bool.false_eq_true, if_false]
    split <;> simp
  rcases split with failed|ok
  · have other := release.route_eq.symm.trans failed
    obtain ⟨bad,grant,_⟩ := first.failed one r.fallback r.assets.failPC failed
    obtain ⟨bad',grant',_⟩ := second.failed two d.fallback d.assets.failPC other
    obtain ⟨f,g,tail,h,k,_⟩ := Recovery.failed_pair used eq bad bad' grant grant'
      first.prepared.ordered r.val d.val
    exact ⟨f,g,_,_,.inl tail,first.reverted one r failed h,second.reverted two d other k⟩
  · have other := release.route_eq.symm.trans ok
    obtain ⟨pub,issued,kept,off⟩ := first.issue one r.assets ok r.val
    obtain ⟨pub',issued',kept',off'⟩ := second.issue two d.assets other d.val
    obtain ⟨f,g,tail,_,h,k,_⟩ := issued.pair issued' eq release
    have left := issued.deliver h off r.assets.back kept r.partLoan r.save
    have right := issued'.deliver k off' d.assets.back kept' d.partLoan d.save
    exact ⟨_,_,_,_,.inr tail,
      ⟨.publish ok issued h,left.receipt first (first.published one r.assets.failPC ok left)
        r.original r.val r.assets.room r.first r.span r.prior⟩,
      ⟨.publish other issued' k,right.receipt second (second.published two d.assets.failPC other right)
        d.original d.val d.assets.room d.first d.span d.prior⟩⟩

end Discv5.RecordChange.X86_64
