import ImportedProofs.Secp256k1Sign.InitHashRISCV64
import ImportedProofs.Secp256k1Sign.InitLeafRISCV64
import ImportedProofs.Secp256k1Sign.RecordScopedHashRISCV64

namespace Discv5.Init.RISCV64.HashCall

open Discv5.Hash.RISCV64
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.RecordBuild.RISCV64 (InPlace outsideHash Policy ScopedRun HashEntry scoped_run
  keccak_public_runs)
open Discv5.IDVerify.RISCV64 (hashCallView)

set_option maxRecDepth 34000
set_option maxHeartbeats 2400000

variable {s t u : CPU} {f : Frame} {l : LinkLayout}

variable {layout : TranslatedMemory} {p : Copy.RISCV64.Placement} {linked : LinkedImage}
    {m n : RegisterMachine}

structure Plan (layout : TranslatedMemory) (p : Copy.RISCV64.Placement) where
  policy : Policy layout p
  tick : Nat

def Return (layout : TranslatedMemory) (p : Copy.RISCV64.Placement) (linked : LinkedImage)
    (s : CPU) (plan : Plan layout p) (m v : RegisterMachine)
    (t : CPU) (events : List Access) :=
  ScopedRun layout p linked s plan.policy plan.tick m events v ∧
    VirtualState layout v t ∧ SystemRegistersAgree m v ∧ RAMFrame p.ordinary m v ∧
    HashReturn s t (hashReference s) ∧ InPlace s t ∧
    ∀ q, outsideHash s q → t.mem.cells q = s.mem.cells q

theorem pair (a : HashEntry layout p linked s m)
    (b : HashEntry layout p linked u n)
    (first : Plan layout p)
    (second : Plan layout p)
    (selected : s.reg 13 = 1) (other : u.reg 13 = 1) (pub : SameHashPublic s u) :
    ∃ v w t y tr, Return layout p linked s first m v t tr ∧ Return layout p linked u second n w y tr := by
  obtain ⟨v,t,tr,one,view,sys,ram,res,regs,_,_,off⟩ := scoped_run a first.policy first.tick selected
  obtain ⟨w,y,ts,two,mapped,system,frame,post,keep,_,_,outside⟩ :=
    scoped_run b second.policy second.tick other
  have same := keccak_public_runs (s := hashCallView layout s s) (t := hashCallView layout u u)
    ⟨pub.source,pub.count,pub.output,pub.select,pub.stack,pub.continuation⟩ selected one two
  subst ts
  exact ⟨v,w,t,y,tr,⟨one,view,sys,ram,res,regs,off⟩,⟨two,mapped,system,frame,post,keep,outside⟩⟩

theorem resume (h : At f s (site .hash))
    (r : HashReturn (invoke l f .hash s) t (hashReference (invoke l f .hash s))) :
    After f .hash t := by
  have fixed := h.invoke_fixed (l := l)
  exact ⟨⟨r.sp.trans fixed.stack,(r.saved (9,16) (by decide) (by decide)).trans fixed.config,
    (r.saved (18,24) (by decide) (by decide)).trans fixed.stage,
    (r.saved (19,32) (by decide) (by decide)).trans fixed.output⟩,r.returns.trans (h.link (l := l))⟩

end Discv5.Init.RISCV64.HashCall
