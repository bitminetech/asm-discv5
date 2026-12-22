import ImportedProofs.Secp256k1Sign.StepTailFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {wake : Bool} {v : CPU}

structure TailFrame (P : Word → Prop) (base : Word) (wake : Bool) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (afterTail wake)
  stack : t.reg 2 = s.reg 2
  scratch : t.reg 20 = s.reg 20
  kept : Stable P s t

theorem TailFrame.loaded (h : TailFrame P base wake s t)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (code : Installed l base s) (rights : Active l base t) :
    Installed l base t := by
  exact code.active rights fun j hj => h.kept _ (text j hj)

open LeanRV64D
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (savedGpr)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory projected_reg)
open Discv5.RecordChange.RISCV64 (projection)

variable {layout : TranslatedMemory} {m out : RegisterMachine}

theorem TailArgument.returned (h : TailArgument l base wake s v)
    (mapped : VirtualState layout m v)
    (pc : out.regs.get? .PC = some (Discv5.LogDistance.RISCV64.link m)) (sp : out.regs.get? .x2 = m.regs.get? .x2)
    (regs : ∀ i < 13, savedGpr out i = savedGpr m i)
    (keep : Stable P v (projection layout out v)) :
    TailFrame P base wake s (projection layout out v) := by
  have same (k : BitVec 5) (eq : readGpr out k = readGpr m k) :
      (projection layout out v).reg k = v.reg k := by
    unfold projection
    rw [projected_reg,eq,mapped.regs.gprs k]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · change (out.regs.get? .PC).getD 0 = _
    have back := mapped.regs.gprs 1
    change (m.regs.get? .x1).map id = _ at back
    rw [Option.map_id,id_eq] at back
    rw [pc,Discv5.LogDistance.RISCV64.link,back]
    exact h.link
  · exact (same 2 (congrArg (Option.map id) sp)).trans h.stack
  · exact (same 20 (congrArg (Option.map id) (regs 5 (by decide)))).trans h.scratch
  · intro q hq
    rw [keep q hq,h.memory]

end Discv5.Step.RISCV64
