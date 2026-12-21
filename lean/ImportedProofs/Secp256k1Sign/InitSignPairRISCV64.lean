import ImportedProofs.Secp256k1Sign.InitTablePairRISCV64
import ImportedProofs.Secp256k1Sign.InitBuildAfterRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change (Same)
open Discv5.RecordBuild.RISCV64 (Covered)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 41000
set_option maxHeartbeats 3000000
attribute [local irreducible] RecordBuild.reference reference nodeId

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c b : Config} {d z : Fn}
    {x : Input} {layout : Reseed.RISCV64.TranslatedMemory} {p : Copy.RISCV64.Placement}

structure Signed (f : Frame) (t : CPU) (c : Config) : Prop where
  pos : After f .build t
  built : Built c (t.reg 10) (stateAt t.mem f.stage)

theorem BuildSite.signed {a : Build.Call l layout p x} {env : a.Environment}
    {tick v out tr} (h : BuildSite f s c d)
    (ok : c.scalar = some d) (cpu : a.cpu = (invoke l f .build s)) (input : x = c.record d) (secret : a.key = c.key)
    (run : a.Scheduled env tick v out tr) (post : Build.Published a v) :
    Signed f (RecordBuild.RISCV64.exitState v) c := by
  have data : Same (stateAt a.cpu.mem f.stage) (Init.stage c d) := by
    rw [cpu,invoke_memory]
    exact h.bytes
  obtain ⟨pos,result⟩ := run.resume h.sitePC h.root cpu post ok input secret data
  exact ⟨pos,result⟩

theorem BuildSite.pair (h : BuildSite f s c d) (k : BuildSite f t b z)
    (pub : Public c b) (ok : c.scalar = some d) (valid : b.scalar = some z)
    (a y : Build.Call l layout p x) (ea : a.Environment) (ey : y.Environment) (ta ty : Nat)
    (left : a.cpu = (invoke l f .build s)) (right : y.cpu = (invoke l f .build t))
    (input : x = c.record d) (sk : a.key = c.key) (other : y.key = b.key) :
    ∃ v w out last tr, a.Scheduled ea ta v out tr ∧ y.Scheduled ey ty w last tr ∧
      Covered layout tr ∧
      Signed f (RecordBuild.RISCV64.exitState v) c ∧ Signed f (RecordBuild.RISCV64.exitState w) b := by
  have next := input.trans (pub.inputs ok valid)
  have same : Discv5.RecordBuild.RISCV64.Public a.cpu y.cpu x a.key y.key := by
    rw [left,right,sk,other]
    have released := pub.records ok valid
    rw [← input,← next] at released
    refine ⟨?_,(h.sitePC.invoke_fixed (l := l)).stack.trans (k.sitePC.invoke_fixed (l := l)).stack.symm,
      (h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm,released⟩
    simp (config := {decide := true}) [RecordBuild.RISCV64.statePtr,invoke,entryState,CPU.put,CPU.reg]
    exact h.root.trans k.root.symm
  obtain ⟨v,w,out,last,tr,one,two,cover,aPost,yPost⟩ := Build.pair a y ea ey ta ty same
  exact ⟨v,w,out,last,tr,one,two,cover,
    h.signed ok left input sk one aPost,k.signed valid right next other two yPost⟩

end Discv5.Init.RISCV64
