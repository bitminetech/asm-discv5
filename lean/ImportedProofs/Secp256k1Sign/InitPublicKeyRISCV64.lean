import ImportedProofs.Secp256k1Sign.InitPublic
import ImportedProofs.Secp256k1PublicKey.RISCV64.Equal

namespace Discv5.Init.RISCV64.KeyCall

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Crypto.Baseline (BorrowScope)
open Discv5.Imported
open Secp256k1PublicKey
open Secp256k1PublicKey.ARM64 (compressedAt)
open Secp256k1PublicKey.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 24000
set_option maxHeartbeats 2100000

variable {p : Addr} {left right : CPU → BorrowScope}
    {s : CallIn p left} {t : CallIn p right} {a b : Config}

def Input (s : CallIn p left) (a : Config) :=
  octets s.cpu.mem (s.cpu.reg 10) 32 = a.key.toList

theorem Input.scalar (h : Input s a) : privateValue s.cpu = ofBytesBE a.key.toList := by
  rw [privateValue,decode_private_at,decodePrivate,private_bytes_eq]
  exact congrArg (fun xs => ofBytesBE xs) h

theorem Input.same (h : Input s a) (k : Input t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : PublicEntry s.cpu t.cpu) : SamePublic s t := by
  refine ⟨cpu,?_⟩
  rw [h.scalar,k.scalar,← not_iff_not,← scalar_none,← scalar_none]
  have valid := pub
  cases l : a.scalar <;> cases r : b.scalar <;> simp [l,r] at valid ⊢

structure Return (s : CallIn p left) (env : Environment s) (a : Config)
    (out : CPU × RegisterMachine) (events : List (List Access)) : Prop where
  ran : NativeSchedule s env events out
  post : NativeResult s out
  bound : events.length ≤ maxSteps
  owned : Owned (left s.cpu) events
  result : match a.keyResult with
    | none => out.1.reg 10 = 4
    | some key => out.1.reg 10 = 0 ∧ compressedAt out.1.mem (s.cpu.reg 11) = key.data.toList

theorem Input.run (h : Input s a) (env : Environment s) :
    ∃ tr out, Return s env a out tr ∧ OutcomeTrace p s.cpu tr := by
  obtain ⟨tr,out,ran,post,bound,owned,seen⟩ := run_in s env
  refine ⟨tr,out,⟨ran,post,bound,owned,?_⟩,seen⟩
  obtain ⟨answer,ok,rc,bytes⟩ := post.value
  rw [h.scalar] at ok
  cases answer with
  | invalid =>
    rw [Config.keyResult,scalar_none.mpr ok]
    exact rc
  | valid encoded =>
    obtain ⟨d,scalar,eq⟩ := public_key (c := a) ok
    rw [Config.keyResult,scalar]
    exact ⟨rc,Eq.trans bytes eq.symm⟩

theorem pair_validity (h : Input s a) (k : Input t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : PublicEntry s.cpu t.cpu) (envS : Environment s) (envT : Environment t) :
    ∃ tr u v, Return s envS a u tr ∧ Return t envT b v tr := by
  obtain ⟨tr,u,x,l⟩ := h.run envS
  obtain ⟨other,v,y,r⟩ := k.run envT
  exact ⟨tr,u,v,x,(same_trace l r (h.same k pub cpu)).symm ▸ y⟩

theorem pair (h : Input s a) (k : Input t b) (pub : Public a b)
    (cpu : PublicEntry s.cpu t.cpu) (envS : Environment s) (envT : Environment t) :
    ∃ tr u v, Return s envS a u tr ∧ Return t envT b v tr :=
  pair_validity h k pub.validity cpu envS envT

end Discv5.Init.RISCV64.KeyCall
