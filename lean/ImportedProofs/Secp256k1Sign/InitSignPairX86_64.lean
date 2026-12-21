import ImportedProofs.Secp256k1Sign.InitTablePairX86_64
import ImportedProofs.Secp256k1Sign.InitBuildAfterX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change (Same)
open Discv5.RecordBuild.X86_64 (Allowed)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 41000
set_option maxHeartbeats 3000000
attribute [local irreducible] RecordBuild.reference reference nodeId

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c b : Config} {d z : Fn}
    {x : Input} {base : Address}

structure Signed (f : Frame) (t : Cpu) (c : Config) : Prop where
  pos : After f .build t
  built : Built c (t.regs.rax) (stateAt (byteView t.mem) f.stage)

theorem BuildSite.signed {a : Build.Call l base x} {env : a.Environment}
    {tick v tr xs} (h : BuildSite f s c d) (space : Space f)
    (ok : c.scalar = some d) (cpu : a.cpu = (invoke l f .build s)) (input : x = c.record d) (secret : a.key = c.key)
    (run : a.Scheduled env tick v tr xs) (post : Build.Published a v) :
    Signed f (execute RecordBuild.X86_64.leave v) c := by
  have data : Same (stateAt (byteView a.cpu.mem) f.stage) (Init.stage c d) := by
    rw [cpu]
    intro i hi
    rw [stateAt,Crypto.X86_64.byteView_read]
    exact (h.sitePC.table_kept (l := l) space i hi).trans (h.bytes i hi)
  obtain ⟨pos,result⟩ := run.resume h.sitePC h.root cpu post ok input secret data
  exact ⟨pos,result⟩

theorem BuildSite.pair (h : BuildSite f s c d) (k : BuildSite f t b z) (space : Space f)
    (pub : Public c b) (ok : c.scalar = some d) (valid : b.scalar = some z)
    (a y : Build.Call l base x) (ea : a.Environment) (ey : y.Environment) (ta ty : Nat)
    (left : a.cpu = (invoke l f .build s)) (right : y.cpu = (invoke l f .build t))
    (input : x = c.record d) (sk : a.key = c.key) (other : y.key = b.key) :
    ∃ v w tr xs ys, a.Scheduled ea ta v tr xs ∧ y.Scheduled ey ty w tr ys ∧
      Allowed a.scope xs ∧ Allowed y.scope ys ∧
      Signed f (execute RecordBuild.X86_64.leave v) c ∧ Signed f (execute RecordBuild.X86_64.leave w) b := by
  have next := input.trans (pub.inputs ok valid)
  have same : Discv5.RecordBuild.X86_64.Public a.cpu y.cpu x a.key y.key := by
    rw [left,right,sk,other]
    have released := pub.records ok valid
    rw [← input,← next] at released
    exact ⟨rfl,h.root.trans k.root.symm,congrArg (· - 8#64) (h.sitePC.stack.trans k.sitePC.stack.symm),
      (pushed l .build f s).trans (pushed l .build f t).symm,released⟩
  obtain ⟨v,w,tr,xs,ys,one,two,allow,allow',aPost,yPost⟩ := Build.pair a y ea ey ta ty same
  exact ⟨v,w,tr,xs,ys,one,two,allow,allow',
    h.signed space ok left input sk one aPost,k.signed space valid right next other two yPost⟩

end Discv5.Init.X86_64
