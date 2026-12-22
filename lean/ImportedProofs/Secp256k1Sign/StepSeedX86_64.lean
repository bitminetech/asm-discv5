import ImportedProofs.Secp256k1Sign.StepSeed
import Equal.Discv5ReseedX86_64

namespace Discv5.Step.X86_64

open Discv5.Reseed.X86_64
open AES128GHASH.RV64 (octets)
open Discv5.IDSign (digest_octets)

set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

open X86
open Crypto.X86_64 (byteView byteView_read)

theorem seed_message {s : Cpu} {c : Input}
    (input : SeedInput (byteView s.mem) (stateKey s) (s.regs.get .rsi) c) :
    (Crypto.Reference.sha256 (message s)).2 = Reseed.reference c.key c.tick.entropy := by
  have k : keyBytes s = c.key.toArray := by
    have h := congrArg Vector.toArray input.key.vector
    simp only [Vector.toArray_ofFn,byteView_read] at h
    exact h
  have e : entropyBytes s = c.tick.entropy.toArray := by
    have h := congrArg Vector.toArray input.entropy.vector
    simp only [Vector.toArray_ofFn,byteView_read] at h
    exact h
  have packed : message s = ⟨88,24,⟨keyBytes s ++ entropyBytes s⟩⟩ :=
    congrArg (fun bs => (⟨88,24,bs⟩ : Crypto.Reference.ByteList)) (concat_bytes s)
  rw [packed,k,e]
  rfl

theorem seed_run {base target branch s out authority before call sha after} {c : Input}
    (entry : Entry base target branch s authority)
    (done : Completed base target branch s out before call sha after)
    (input : SeedInput (byteView s.mem) (stateKey s) (s.regs.get .rsi) c) :
    octets (byteView out.mem) (stateKey s) 32 = (Reseed.reference c.key c.tick.entropy).toList := by
  have h := _root_.X86_64.discv5_reseed.equal.reference.2 _ _ _ _ _ _ _ _ _ _ entry done
  rw [keyOutput,seed_message input] at h
  exact digest_octets h

open Crypto.X86_64 (platformState)
open Crypto.Baseline (Authority)

namespace Reseeding

variable {base target : Val} {branch : UInt32} {s t : Cpu} {a b : Input} {x y : Authority}

structure Trace where
  before : List Crypto.X86_64.Event
  call : List Crypto.X86_64.Event
  sha : List Crypto.X86_64.Event
  after : List Crypto.X86_64.Event

def Trace.events (tr : Trace) := tr.before ++ tr.call ++ tr.sha ++ tr.after

structure Return (base target : Val) (branch : UInt32) (s out : Cpu)
    (x : Authority) (a : Input) (tr : Trace) : Prop where
  ran : Completed base target branch s out tr.before tr.call tr.sha tr.after
  result : SerialExecution base target branch s out x tr.before tr.call tr.sha tr.after
  abi : Discv5.Reseed.X86_64.abi s out
  platform : platformState out = platformState s
  access : ∀ e ∈ tr.events, Authorized x e
  digest : octets (byteView out.mem) (stateKey s) 32 = (Reseed.reference a.key a.tick.entropy).toList

theorem run (h : Entry base target branch s x)
    (input : SeedInput (byteView s.mem) (stateKey s) (s.regs.get .rsi) a) :
    ∃ tr out, Return base target branch s out x a tr := by
  have eq := _root_.X86_64.discv5_reseed.equal
  obtain ⟨out,before,call,sha,after,done,abi⟩ := eq.termination.1 _ _ _ _ _ h
  obtain ⟨result,platform⟩ := eq.effects _ _ _ _ _ _ _ _ _ _ h done
  have auth := (eq.memorySafety _ _ _ _ _ _ _ _ _ _ h done).2
  exact ⟨⟨before,call,sha,after⟩,out,done,result,abi,platform,auth,seed_run h done input⟩

theorem pair (h : Entry base target branch s x) (k : Entry base target branch t y)
    (left : SeedInput (byteView s.mem) (stateKey s) (s.regs.get .rsi) a)
    (right : SeedInput (byteView t.mem) (stateKey t) (t.regs.get .rsi) b)
    (pub : PublicInputs s t) :
    ∃ tr u v, Return base target branch s u x a tr ∧ Return base target branch t v y b tr := by
  obtain ⟨tr,u,f⟩ := run h left
  obtain ⟨other,v,g⟩ := run k right
  obtain ⟨p,q,r,w,_⟩ := _root_.X86_64.discv5_reseed.equal.publicTrace
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h k pub f.ran g.ran
  have same : tr = other := by cases tr; cases other; congr
  exact ⟨tr,u,v,f,same.symm ▸ g⟩

end Reseeding

end Discv5.Step.X86_64
