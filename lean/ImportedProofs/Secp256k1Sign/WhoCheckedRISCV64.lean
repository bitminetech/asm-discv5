import ImportedProofs.Secp256k1Sign.WhoKeyRunRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (NativeEffects projectedCPU projectedMemory projected_permissions_rwx
    projected_read projected_reg)
open Discv5.Random.RISCV64 (ExactRun Boundary ticks run_wrapper_fixed)
open Discv5.SendMessage.RISCV64 (Scheduled scheduled_steps)
open Discv5.PacketEncode.RISCV64 (translation)

open Discv5.Init.RISCV64.KeyCall (CallIn Environment Return fullStack outputArea)
open Discv5.PacketEncode (SameBytes)

variable {j : Nat} {a : DrawSpace} {link : Hash.RISCV64.LinkedImage} {tr : List Access}
    {y v w : RegisterMachine}
attribute [local irreducible] keyContext publicKey ephemeral

variable {other : TranslatedMemory} {memory : Addr → Prop} {d : Runtime other memory}
    {q : Placement} {b : DrawSpace} {m' n' z' y' v' w' : RegisterMachine}

open Crypto.Secp256k1.PublicKey.RISCV64 (acceptedBound)

structure KeyTrace where
  localEvents : List (List Access)
  search : List RequestFind.RISCV64.Access
  random : List Access
  randomTicks : Nat
  key : List (List Access)

noncomputable def keyEvents (r : Runtime layout ordinary) (i : Input) (n v : RegisterMachine) (t : CPU) :=
  pointEvents r i n v ++ [wrapperObservations t (block r.link (.test .key))]

inductive KeyRun (r : Runtime layout ordinary) (p : Placement) (a : DrawSpace)
    (link : Hash.RISCV64.LinkedImage) (i : Input) (j : Nat) :
    KeyTrace → CPU × RegisterMachine → RegisterMachine → Prop where
  | done {m n z y v w xs tr key out last} (ready : ReadyKey r p a link i j m n z y v w xs tr)
      (port : PointPort r i n v w) (ran : Return port.call port.env (keyContext i) out key)
      (checked : Checked r i j out last) :
      KeyRun r p a link i j
        ⟨keyEvents r i n v out.1,xs,tr,ticks link (scalarEntry r i n),key⟩ out last

theorem KeyRun.result {tr out last} (h : KeyRun r p a link i j tr out last) :
    Checked r i j out last ∧ tr.search.length ≤ 3941 ∧ tr.key.length ≤ acceptedBound := by
  cases h with
  | done ready port ran checked =>
    exact ⟨checked,ready.before.before.lookup.run.bound,ran.bound⟩

theorem AnswerEntry.pair (left : AnswerEntry r p a link i j) (right : AnswerEntry d q b link k j)
    (same : Common r d) (pub : ControlPublic i k) :
    ∃ trace out last out' last', KeyRun r p a link i j trace out last ∧
      KeyRun d q b link k j trace out' last' ∧ out.1.reg 10 = out'.1.reg 10 ∧
      (afterKeyTest r i out.1).pc = (afterKeyTest d k out'.1).pc := by
  obtain ⟨m,n,z,y,v,w,m',n',z',y',v',w',xs,tr,x,y,_,cost⟩ := left.draw_pair right same pub
  obtain ⟨c⟩ := left.point x
  obtain ⟨f⟩ := right.point y
  obtain ⟨ev,out,out',one,two⟩ := x.pair y same pub c f
  obtain ⟨last,first⟩ := x.check c.rights one
  obtain ⟨last',second⟩ := y.check f.rights two
  have pc := first.ip.trans ((congrArg (· + 106) same.pc).trans second.ip.symm)
  have eq := Segment.public .key d.link pc trivial
  simp only [Segment.part] at eq
  have trace : keyEvents r i n v out.1 = keyEvents d k n' v' out'.1 := by
    rw [keyEvents,keyEvents,x.same y same pub.toSearchPublic,same.link,eq]
  refine ⟨_,out,last,out',last',.done x c one first,?_,
    (first.selected.pair second.selected pub left.wait).1,?_⟩
  · rw [trace,cost]
    exact .done y f two second
  · simp only [afterKeyTest,same.pc,pub.drawn j left.wait]

end Discv5.OnWhoareyou.RISCV64
