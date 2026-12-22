import ImportedProofs.Secp256k1Sign.DatagramSavedRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

open Discv5.PacketDecode.RISCV64 (Timeline ticks budget)
open Discv5.Reseed.RISCV64 (projectedMemory)
open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI)

variable {g : Decoder} {plan : Timeline g.layout g.ordinary} {ops : List instruction}
  {events : List PacketDecode.RISCV64.Observation} {v f : RegisterMachine} {u w : CPU}
  {a : Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v}

def Frozen (layout : TranslatedMemory) (g : Decoder) (plan : Timeline g.layout g.ordinary) (q : Word) :=
  ¬g.layout.owned (layout.backing q) ∧
    ∀ p, some p ∈ ticks plan 0 budget → p.physical ≠ layout.backing q

theorem Routed.keep (h : Routed layout a plan ops events f w)
    (view : VirtualState layout v (toDecoder r.link r.initial.pc u))
    (q : Word) (off : Frozen layout g plan q) :
    (projectedMemory layout f (toDecoder r.link r.initial.pc u).mem).read8 q =
      (toDecoder r.link r.initial.pc u).mem.read8 q := by
  by_cases seen : layout.observed q
  · rw [projected_read seen,← view.ram _ seen,h.run.full.frame.outside]
    rintro (owned | ⟨peer,hw,hit⟩)
    · exact off.1 owned
    · exact off.2 peer (ticks_subset (h.run.full.bounded a.entry.context) plan hw) hit
  · classical
    simp [projectedMemory,Arm64.Memory.read8,seen]

def Runtime.statusTick (r : Runtime layout ordinary) (t : CPU)
    (xs ys : List Copy.RISCV64.Access) (ops : List instruction) :=
  r.decodeTick t xs ys + r.width .decode + 1 + ops.length

theorem Routed.drop (h : Routed layout a plan ops events f w)
    (front : FrontRun r p b i m n o z v t u xs ys) (bad : reference i = none)
    (text : TextProtection r g plan)
    (frame : ∀ j < 104, let q := frameSP r.initial+BitVec.ofNat 64 j
      OutsideCopies b layout.backing q ∧ Frozen layout g plan q)
    (even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1)
    (access : SafeOperands (decideRoute (returnedCPU layout (toDecoder r.link r.initial.pc u) w f)) .exit) :
    let cpu := returnedCPU layout (toDecoder r.link r.initial.pc u) w f
    let last := decideRoute cpu
    let tick := r.statusTick t xs ys ops
    ∃ k out, r.routeRun tick f cpu k ∧ r.localRun (tick + r.width .status) k last .exit out ∧
      Running r out (exitState last) ∧ WrapperReturnABI r.initial (exitState last) ∧
      (exitState last).mem = cpu.mem := by
  let cpu := returnedCPU layout (toDecoder r.link r.initial.pc u) w f
  have running := h.running front.here text
  obtain ⟨pc,_,_,result,_⟩ := h.run.returned
  have no : cpu.reg 10 ≠ 0 := result ▸ (drop_status i).mpr bad
  obtain ⟨k,route,done⟩ := running.route (r.statusTick t xs ys ops) pc
    (fun yes => False.elim (no yes))
  obtain ⟨ip,mem⟩ := h.dropped bad
  have keep := front.saved (fun j hj => (frame j hj).1)
  have saved : Saved r.initial (decideRoute cpu) := by
    intro j hj
    rw [mem]
    exact (h.keep front.here.mapped _ (frame j hj).2).trans (keep j hj)
  obtain ⟨out,path,last,abi,stable⟩ := done.finish (r.statusTick t xs ys ops + r.width .status)
    ip h.selected.stack saved even access
  exact ⟨k,out,route,path,last,abi,stable.trans mem⟩

end Discv5.OnDatagram.RISCV64
