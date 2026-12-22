import ImportedProofs.Secp256k1Sign.DatagramFrontTraceRISCV64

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

open Discv5.PacketDecode.RISCV64 (stackBuffer scope ticks Timeline budget)
open Discv5.Reseed.RISCV64 (projectedMemory projected_permissions_rwx projection_eager)

structure Landing (g : Decoder) (l : LinkLayout) (base sp : Word) (b : Buffers)
    (i : Input) (s : CPU) (m : RegisterMachine) : Prop where
  entry : DecodeEntry g (decodeSite l base b sp) i s m
  valid : i.Valid
  stored : Stored b i s.mem
  ctx : s.reg 26 = b.scratch

variable {g : Decoder} {base sp : Word}

theorem FrontRun.land {v u} (a : FrontRun r p b i m n o z v t u xs ys)
    (off : ∀ j < 32, RecordChange.RISCV64.Outside r.initial (b.scratch + BitVec.ofNat 64 j))
    (state : r.initial.mem.read64 (b.scratch+8) = b.state)
    (entry : PacketDecode.RISCV64.Context g.layout g.ordinary g.placement g.image
      (g.borrow i (toDecoder r.link r.initial.pc u)) i.inbound i.node v) :
    Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v := by
  obtain ⟨ok,data,ctx⟩ := a.copied.ready off state a.project g entry
  exact ⟨ok,a.stage.begin.start.valid,data,ctx⟩

noncomputable def returnedCPU (layout : TranslatedMemory) (s t : CPU) (n : RegisterMachine) :=
  {t with mem := projectedMemory layout n s.mem}

structure Continuation (layout : TranslatedMemory) (a : Landing g l base sp b i s m)
    (plan : Timeline g.layout g.ordinary) : Prop where
  view : VirtualState layout m s
  space : DecodeSpace b (stackBuffer s)
  kept : ∀ q, retained b q → layout.observed q ∧ layout.backing q = g.layout.backing q
  header : ∀ j < 1064, let q := b.scratch+136+BitVec.ofNat 64 j
    layout.observed q ∧ layout.backing q = g.layout.backing q
  unique : ∀ p, retained b p → ∀ q, (scope g.image s i.inbound.size).exclusive q →
    g.layout.backing q = g.layout.backing p → q = p
  peer : ∀ p, retained b p → ∀ w, some w ∈ ticks plan 0 budget →
    w.physical ≠ g.layout.backing p

structure Routed (layout : TranslatedMemory) (a : Landing g l base sp b i s m)
    (plan : Timeline g.layout g.ordinary) (ops : List instruction)
    (events : List PacketDecode.RISCV64.Observation) (n : RegisterMachine) (t : CPU) : Prop where
  run : Decoded a.entry plan ops events n t
  selected : let v := returnedCPU layout s t n
    Selected base sp b i v (decideRoute v)
  dropped : let v := returnedCPU layout s t n
    reference i = none → (decideRoute v).pc = base+192 ∧ (decideRoute v).mem = v.mem
  delivered : ∀ msg, reference i = some msg →
    Delivered b i msg (dispatchTo l base msg.destination (decideRoute (returnedCPU layout s t n))).mem

end Discv5.OnDatagram.RISCV64
