import ImportedProofs.Secp256k1Sign.InitPointKeepX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.X86_64

set_option maxRecDepth 44000
set_option maxHeartbeats 3700000
attribute [local irreducible] reference nodeId

variable {s t u v : Cpu} {f : Frame} {p : LeafPlan f} {a : Config}
    {q : Address} {n : Nat} {d : Fn} {tr : PointTrace} {ts : DigestTrace}

def OutsideDigest (p : LeafPlan f) (s : Cpu) (q : Address) (n : Nat) :=
  ∀ i < n, let b := q + BitVec.ofNat 64 i
           ¬ (writableStack (invoke p.link f .hash s)).Contains b ∧
           ¬ (digestOutput (invoke p.link f .hash s)).Contains b

theorem DigestRun.kept (h : DigestRun p s t a d ts) (off : OffLink f q n)
    (away : OutsideDigest p s q n) :
    ∀ i < n, window t.mem.read q i = window s.mem.read q i := by
  obtain ⟨⟨r⟩,xs,done,_⟩ := h.call
  have entry := h.site.loan r.grant
  have keep := (_root_.X86_64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ _ _ entry done.1).1
  intro i hi
  obtain ⟨st,dst⟩ := away i hi
  exact (keep _ st dst).trans (h.site.sitePC.push_keeps (l := p.link) off i hi)

theorem OutsideStage.separate (h : OutsideStage p q n) (i : Nat) (hi : i < n)
    (j : Nat) (hj : j < 2096) : q + BitVec.ofNat 64 i ≠ f.stage + BitVec.ofNat 64 j :=
  fun eq => h.apart i hi j hj (congrArg id eq)

structure ConfigSpace (p : LeafPlan f) (u v : Cpu) : Prop where
  expand : OutsidePoint p u f.config 152
  hash : OutsideDigest p (atHash v) f.config 152

theorem PointRun.ready_limits (h : PointRun p s u v a d tr)
    (hash : DigestRun p (atHash v) t a d ts)
    (off : OutsideStage p f.config 152) (space : ConfigSpace p u v) :
    LimitInput (byteView t.mem) f.config f.stage a := by
  refine ⟨?_,off.separate⟩
  intro i hi
  exact (hash.kept off.link space.hash i hi).trans
    ((h.kept off space.expand i hi).trans (h.config i hi))

def atSeed (s : Cpu) (_a : Config) := execute limits s

theorem PointRun.seed (h : PointRun p s u v a d tr)
    (hash : DigestRun p (atHash v) t a d ts)
    (off : OutsideStage p f.config 152) (space : ConfigSpace p u v) :
    SeedSite f (atSeed t a) a d :=
  hash.post.install (h.ready_limits hash off space)

end Discv5.Init.X86_64
