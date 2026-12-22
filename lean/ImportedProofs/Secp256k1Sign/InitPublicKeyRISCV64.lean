import ImportedProofs.Secp256k1Sign.InitSupplierKey
import ImportedProofs.Secp256k1Sign.InitKeyNativeRISCV64
import ImportedProofs.Secp256k1Sign.InitPacked

namespace Discv5.Init.RISCV64.KeyCall

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.PublicKey
open Crypto.Secp256k1.PublicKey.RISCV64
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 24000
set_option maxHeartbeats 2100000

variable {p : Addr} {left right : CPU → BorrowScope}
    {s : CallIn p left} {t : CallIn p right} {a b : Config}

def Input (s : CallIn p left) (a : Config) :=
  octets s.cpu.mem (s.cpu.reg 10) 32 = a.key.toList

theorem Input.scalar (h : Input s a) : inputValue s.cpu = ofBytesBE a.key.toList :=
  SupplierKey.key_value h

theorem Input.same (h : Input s a) (k : Input t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : PublicEntry s.cpu t.cpu) : SamePublic s.cpu t.cpu := by
  refine ⟨s.body.pc.trans t.body.pc.symm,cpu.stack,cpu.returnAddress,cpu.key,cpu.output,?_⟩
  rw [h.scalar,k.scalar,SupplierKey.valid_key,SupplierKey.valid_key,pub]

structure Return (s : CallIn p left) (env : Environment s) (a : Config)
    (out : CPU × RegisterMachine) (events : List (List Access)) : Prop where
  ran : NativeSchedule s env events out
  post : NativeResult s out
  bound : events.length ≤ acceptedBound
  owned : Owned (left s.cpu) events
  result : match a.keyResult with
    | none => out.1.reg 10 = 4
    | some key => out.1.reg 10 = 0 ∧ compressedAt out.1.mem (s.cpu.reg 11) = key.data.toList

inductive Finished (s t : CPU) : Prop where
  | accept (validKey : valid (inputValue s) = true) (result : Accepted s t (acceptedPair s))
  | reject (invalid : valid (inputValue s) = false) (result : Rejected s t)

theorem Input.run (h : Input s a) (env : Environment s) {events out}
    (run : Replay (imagesAt p) s.cpu events out) (done : Finished s.cpu out)
    (size : events.length ≤ acceptedBound) : ∃ n, Return s env a (out,n) events := by
  have key := SupplierKey.reference_key a
  rw [← h.scalar] at key
  cases done with
  | reject bad r =>
    obtain ⟨n,path,post,owned⟩ := s.native env run r.pc r.stack r.savedRegs (fun q st _ => r.outside q st)
    refine ⟨n,path,post,size,owned,?_⟩
    have eq : derive (inputValue s.cpu) = none := by simp [derive,bad]
    rw [← key,eq]
    exact r.status
  | accept good r =>
    obtain ⟨n,path,post,owned⟩ := s.native env run r.pc r.stack r.savedRegs r.outside
    refine ⟨n,path,post,size,owned,?_⟩
    have eq : derive (inputValue s.cpu) = some (encode (acceptedPair s.cpu)) := by
      simp only [derive,good,if_true,acceptedPair]
    rw [← key,eq]
    refine ⟨r.status,?_⟩
    rw [compress_octets]
    simpa only [Vector.toList_toArray] using SupplierKey.read_key r.bytes

theorem pair_validity (h : Input s a) (k : Input t b) (pub : a.scalar.isSome = b.scalar.isSome)
    (cpu : PublicEntry s.cpu t.cpu) (envS : Environment s) (envT : Environment t) :
    ∃ tr u v, Return s envS a u tr ∧ Return t envT b v tr := by
  have same := h.same k pub cpu
  suffices ∃ u v tr, Replay (imagesAt p) s.cpu tr u ∧ Replay (imagesAt p) t.cpu tr v ∧
      Finished s.cpu u ∧ Finished t.cpu v ∧ tr.length ≤ acceptedBound by
    obtain ⟨u,v,tr,l,r,x,y,size⟩ := this
    obtain ⟨m,first⟩ := h.run envS l x size
    obtain ⟨n,second⟩ := k.run envT r y size
    exact ⟨tr,_,_,first,second⟩
  cases ok : valid (inputValue s.cpu) with
  | false =>
    have other := same.acceptance.symm.trans ok
    obtain ⟨l,x⟩ := rejected_replay s.body ok
    obtain ⟨r,y⟩ := rejected_replay t.body other
    have trace := rejection_public s.body t.body same ok
    refine ⟨_,_,rejectedEvents s.cpu,l,?_,.reject ok x,.reject other y,Supplier.rejected_bound _⟩
    rw [trace]
    exact r
  | true =>
    obtain ⟨u,v,tr,l,r,x,y,size⟩ := Supplier.accept_bounded s.body t.body same ok
      (fun r => s.fetch (.affine (.leaf r))) (fun r => t.fetch (.affine (.leaf r)))
    exact ⟨u,v,tr,l,r,.accept ok x,.accept (same.acceptance.symm.trans ok) y,size⟩

theorem pair (h : Input s a) (k : Input t b) (pub : Public a b)
    (cpu : PublicEntry s.cpu t.cpu) (envS : Environment s) (envT : Environment t) :
    ∃ tr u v, Return s envS a u tr ∧ Return t envT b v tr :=
  pair_validity h k pub.validity cpu envS envT

end Discv5.Init.RISCV64.KeyCall
