import ImportedProofs.Secp256k1Sign.InitPublic
import ImportedProofs.Secp256k1PublicKey.X86_64.Equal

namespace Discv5.Init.X86_64.KeyCall

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView)
open Discv5.Imported
open Secp256k1PublicKey
open Secp256k1PublicKey.ARM64 (compressedAt)
open Secp256k1PublicKey.X86_64
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {p : Val} {s t : Cpu} {a b : Config} {left right : BorrowScope}

structure Entry (p : Val) (s : Cpu) (a : Config) (scope : BorrowScope) where
  authority : Authority
  resources : CallResources p authority scope s
  bytes : octets (byteView s.mem) (s.regs.get .rdi) 32 = a.key.toList

theorem Entry.scalar (h : Entry p s a left) : scalarOf s = ofBytesBE a.key.toList := by
  rw [scalarOf,decodePrivate,private_bytes_eq,h.bytes]
  rfl

theorem Entry.validity (h : Entry p s a left) (k : Entry p t b right) (pub : a.scalar.isSome = b.scalar.isSome) :
    validScalar (scalarOf s) ↔ validScalar (scalarOf t) := by
  rw [h.scalar,k.scalar,← not_iff_not,← scalar_none,← scalar_none]
  have valid := pub
  cases l : a.scalar <;> cases r : b.scalar <;> simp [l,r] at valid ⊢

def budget := Secp256k1PointMul.X86_64.instructionCount +
  Secp256k1PointAffine.X86_64.Bounds.maxSteps + 100

structure Return (h : Entry p s a left) (env : Environment left) (tick : Nat)
    (out : Cpu) (tr : List Event) : Prop where
  ran : ObservableReturn p h.authority env tick s out tr
  post : ∃ answer, ScheduledOutcome s out answer
  result : match a.keyResult with
    | none => out.regs.get .rax = 4
    | some key => out.regs.get .rax = 0 ∧
        compressedAt (byteView out.mem) (s.regs.get .rsi) = key.data.toList

theorem Entry.finish (h : Entry p s a left) {env : Environment left} {tick out tr answer}
    (run : ObservableReturn p h.authority env tick s out tr)
    (post : ScheduledOutcome s out answer) : Return h env tick out tr := by
  have ok := post.reference
  rw [h.scalar] at ok
  refine ⟨run,⟨answer,post⟩,?_⟩
  cases answer with
  | invalid =>
    rw [Config.keyResult,scalar_none.mpr ok]
    exact post.status
  | valid encoded =>
    obtain ⟨d,scalar,eq⟩ := public_key (c := a) ok
    rw [Config.keyResult,scalar]
    exact ⟨post.status,Eq.trans post.output eq.symm⟩

theorem pair_validity (h : Entry p s a left) (k : Entry p t b right) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : PublicEntry s t) (envS : Environment left) (envT : Environment right)
    (tickS tickT : Nat) :
    ∃ tr u v, Return h envS tickS u tr ∧ Return k envT tickT v tr ∧ tr.length ≤ budget := by
  obtain ⟨tr,u,v,_,_,ran,run,bound,x,y⟩ :=
    callable envS envT h.resources k.resources cpu (h.validity k pub) tickS tickT
  exact ⟨tr,u,v,h.finish ran x,k.finish run y,bound⟩

theorem pair (h : Entry p s a left) (k : Entry p t b right) (pub : Public a b)
    (cpu : PublicEntry s t) (envS : Environment left) (envT : Environment right)
    (tickS tickT : Nat) :
    ∃ tr u v, Return h envS tickS u tr ∧ Return k envT tickT v tr ∧ tr.length ≤ budget :=
  pair_validity h k pub.validity cpu envS envT tickS tickT

end Discv5.Init.X86_64.KeyCall
