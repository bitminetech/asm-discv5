import ImportedProofs.Secp256k1Sign.DatagramRouteFieldsRISCV64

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

open Discv5.PacketDecode.RISCV64 (scope ticks ticks_append Timeline budget)
open Discv5.Reseed.RISCV64 (projectedMemory projected_permissions_rwx projection_eager)

variable {g : Decoder} {base sp : Word}
  {a : Landing g l base sp b i s m} {plan : Timeline g.layout g.ordinary}
  {ops : List instruction} {events : List PacketDecode.RISCV64.Observation}


attribute [local irreducible] applyArgs Arm64.Memory.read64 Arm64.Memory.write64

open Discv5.RecordBuild.RISCV64 (wrapperObservations)
def routeEvents (l : LinkLayout) (t : CPU) :=
  (wrapperObservations t (block l .status),
   if t.reg 10 = 0 then wrapperObservations (statusTest.step t) (block l .message) else [],
   if t.reg 10 = 0 then
     if flag (statusTest.step t) = 0 then [] else wrapperObservations (applyArgs resetArgs (statusTest.step t)) (block l .challenge)
   else [])

theorem RouteFields.public {j : Input} {v : CPU} (left : RouteFields base b i t)
    (right : RouteFields base b j v) (l : LinkLayout) (h : OnDatagram.Public i j) :
    routeEvents l t = routeEvents l v := by
  have code : t.reg 10 = 0 ↔ v.reg 10 = 0 := by
    rw [left.code,right.code];exact h.success
  have test := Segment.public .status l (left.pc.trans right.pc.symm) trivial
  unfold routeEvents
  simp only [Segment.part] at test
  rw [test]
  by_cases ok : t.reg 10 = 0
  · have good := code.mp ok
    have pair := h.test (left.code.symm.trans ok) left.dest right.dest
    have msg := Segment.public .message l ((left.start ok).trans (right.start good).symm)
      (left.ctx.trans right.ctx.symm)
    simp only [Segment.part] at msg
    rw [if_pos ok,if_pos good,if_pos ok,if_pos good,msg]
    by_cases hit : flag (statusTest.step t) = 0
    · rw [if_pos hit,if_pos (pair.1.mp hit)]
    · have miss := mt pair.1.mpr hit
      have stage := Segment.public .challenge l ((left.second ok hit).trans (right.second good miss).symm) trivial
      simp only [Segment.part] at stage
      rw [if_neg hit,if_neg miss,stage]
  · simp only [if_neg ok,if_neg (mt code.mpr ok)]

end Discv5.OnDatagram.RISCV64
