import ImportedProofs.Secp256k1Sign.InitHardwareRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

open Discv5.RecordBuild.Change (window)

def initialHistory (q : Boot g label a) (u : CPU) : History :=
  [(.args .stage,q.cpu),(.call .stage,startCPU q.cpu),(.args .publicKey,u)]

def keyHistory (q : Boot g label a) (u v : CPU) : History :=
  initialHistory q u ++ [(.call .publicKey,atKey u),(.checkKey,v)]

def keyCallees (tr : StartTrace) : Callees := [.zero tr.zero,.derive tr.derive]

theorem Hardware.derive (h : Hardware q) {r : ZeroLoan p .stage (startCPU q.cpu)} {tr}
    (gate : Gate q [(.args .stage,q.cpu)] [] (startCPU q.cpu) .stage r.m)
    (zero : ZeroRun r 2096 u tr) (key : KeySite f (atKey u)) :
    ∃ k : KeyAccess p.link f (atKey u), k.key.layout = p.layout ∧ k.key.ordinary = p.ordinary ∧
      Gate q (initialHistory q u) [.zero tr] (atKey u) .publicKey k.key.machine := by
  have pos := zero.resume gate.sitePC
  have kept := q.access.stage.front.launch.stage.outside zero q.text.first.key.stage
  rw [pos.key_call.2.1] at kept
  have reached : Reached q [(.args .stage,q.cpu),(.call .stage,startCPU q.cpu)] [.zero tr] u := by
    have same := zero.permissions
    obtain ⟨n,run,proj,rfl⟩ := zero
    exact gate.release (.zero r (.inl ⟨rfl,rfl⟩) (r.entry gate.sitePC) run proj) proj.mapped same kept
  have args := reached.step h.toPlatform (.args .publicKey) pos rfl
  obtain ⟨_,entry⟩ := args.jump h.toPlatform key.sitePC
  obtain ⟨k,eq,layout,ram⟩ := h.key entry
  exact ⟨k,layout,ram,eq.symm ▸ entry⟩

structure Begun (q : Boot g label a) (u v : CPU) (tr : StartTrace) : Prop where
  started : Started p q.cpu u v a tr
  reached : Reached q (keyHistory q u v) (keyCallees tr) (evalArgs keyTest v)

theorem Hardware.checked (h : Hardware q) (k : KeyAccess p.link f (atKey u))
    (layout : k.key.layout = p.layout) (ram : k.key.ordinary = p.ordinary) {tr : StartTrace}
    (gate : Gate q (initialHistory q u) [.zero tr.zero] (atKey u) .publicKey k.key.machine)
    (began : Started p q.cpu u v a tr)
    (run : KeyCall.Return k.key k.env a (v,n) tr.derive) : Begun q u v tr := by
  have off := q.text.first.key
  have mapped : VirtualState p.layout n v := layout ▸ run.post.state
  obtain ⟨_,zero⟩ := began.stage
  have old := began.launch.stage.outside zero off.stage
  have next := began.kept off
  have reached := gate.release (.derive k layout ram run) mapped (began.permissions off)
    (fun i hi => (next i hi).trans (old i hi).symm)
  exact ⟨began,reached.step h.toPlatform .checkKey ⟨began.result.pos,began.key_status⟩ rfl⟩

theorem Hardware.begin_pair {w : Boot g label b} (h : Hardware q) (k : Hardware w) (pub : Public a b) :
    ∃ u v y z tr, Begun q u v tr ∧ Begun w y z tr := by
  have left := q.access.stage.front.launch
  have right := w.access.stage.front.launch
  obtain ⟨r,x⟩ := h.staging
  obtain ⟨j,y⟩ := k.staging
  obtain ⟨u,z,xs,one,two,keyL,keyR⟩ := left.stage.advance_pair right.stage r j
  obtain ⟨l,layoutL,ramL,jumpL⟩ := h.derive x one keyL
  obtain ⟨m,layoutR,ramR,jumpR⟩ := k.derive y two keyR
  have dataL := left.key one
  have dataR := right.key two
  obtain ⟨ys,v,out,runL,runR,doneL,doneR⟩ :=
    keyL.pair keyR p.space dataL dataR l m pub
  exact ⟨u,v.1,z,out.1,⟨xs,ys⟩,
    h.checked l layoutL ramL jumpL ⟨left,⟨r,one⟩,keyL,dataL,⟨l,v.2,runL⟩,doneL⟩ runL,
    k.checked m layoutR ramR jumpR ⟨right,⟨j,two⟩,keyR,dataR,⟨m,out.2,runR⟩,doneR⟩ runR⟩

end Discv5.Init.RISCV64
