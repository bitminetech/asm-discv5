import ImportedProofs.Secp256k1Sign.InitTablePairARM64
import ImportedProofs.Secp256k1Sign.InitBuildAfterARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change (Same)
open Discv5.RecordBuild.ARM64 (Allowed)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 41000
set_option maxHeartbeats 3000000
attribute [local irreducible] RecordBuild.reference reference nodeId

variable {s t : State} {f : Frame} {l : LinkLayout} {c b : Config} {d z : Fn}
    {x : Input} {base : Address}

structure Signed (f : Frame) (t : State) (c : Config) : Prop where
  pos : After f .build t
  built : Built c (t.readReg64 .x0) (stateAt t.mem f.stage)

theorem BuildSite.signed {a : Build.Call l base x} {env : a.Environment}
    {tick v tr xs} (h : BuildSite f s c d)
    (ok : c.scalar = some d) (cpu : a.cpu = (invoke l f .build s)) (input : x = c.record d) (secret : a.key = c.key)
    (run : a.Scheduled env tick v tr xs) (post : Build.Published a v) :
    Signed f (runDecoded RecordBuild.ARM64.leave v) c := by
  have data : Same (stateAt a.cpu.mem f.stage) (Init.stage c d) := by
    rw [cpu]
    exact h.bytes
  obtain ⟨pos,result⟩ := run.resume h.sitePC h.root cpu post ok input secret data
  exact ⟨pos,result⟩

theorem BuildSite.pair (h : BuildSite f s c d) (k : BuildSite f t b z)
    (pub : Public c b) (ok : c.scalar = some d) (valid : b.scalar = some z)
    (a y : Build.Call l base x) (ea : a.Environment) (ey : y.Environment) (ta ty : Nat)
    (left : a.cpu = (invoke l f .build s)) (right : y.cpu = (invoke l f .build t))
    (input : x = c.record d) (sk : a.key = c.key) (other : y.key = b.key) :
    ∃ v w tr xs ys, a.Scheduled ea ta v tr xs ∧ y.Scheduled ey ty w tr ys ∧
      Allowed a.scope xs ∧ Allowed y.scope ys ∧
      Signed f (runDecoded RecordBuild.ARM64.leave v) c ∧ Signed f (runDecoded RecordBuild.ARM64.leave w) b := by
  have next := input.trans (pub.inputs ok valid)
  have same : Discv5.RecordBuild.ARM64.Public a.cpu y.cpu x a.key y.key := by
    rw [left,right,sk,other]
    have released := pub.records ok valid
    rw [← input,← next] at released
    exact ⟨rfl,h.root.trans k.root.symm,h.sitePC.stack.trans k.sitePC.stack.symm,
      (h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm,released⟩
  obtain ⟨v,w,tr,xs,ys,one,two,allow,allow',aPost,yPost⟩ := Build.pair a y ea ey ta ty same
  exact ⟨v,w,tr,xs,ys,one,two,allow,allow',
    h.signed ok left input sk one aPost,k.signed valid right next other two yPost⟩

end Discv5.Init.ARM64
