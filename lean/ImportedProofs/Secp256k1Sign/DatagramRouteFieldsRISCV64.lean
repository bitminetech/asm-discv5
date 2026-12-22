import ImportedProofs.Secp256k1Sign.DatagramDecisionTrace
import ImportedProofs.Secp256k1Sign.DatagramRouteRunRISCV64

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

structure RouteFields (base : Word) (b : Buffers) (i : Input) (t : CPU) : Prop where
  pc : t.pc = base+130
  code : t.reg 10 = status i
  start : t.reg 10 = 0 → (statusTest.step t).pc = base+132
  ctx : (statusTest.step t).reg 26 = b.scratch
  dest : ∀ d, reference i = some d → fromFlag (flag (statusTest.step t)) = d.destination
  second : t.reg 10 = 0 → flag (statusTest.step t) ≠ 0 →
    (applyArgs resetArgs (statusTest.step t)).pc = base+176

theorem Routed.fields (p : Routed layout a plan ops events n t) (h : Continuation layout a plan) :
    RouteFields base b i (returnedCPU layout s t n) := by
  let u := returnedCPU layout s t n
  obtain ⟨ip,_,kept,code,_⟩ := p.run.returned
  have pc : u.pc = base+130 := ip
  have header (j : Nat) (hj : j < 1064) : Viewed g n u.mem (b.scratch+136+BitVec.ofNat 64 j) := by
    have seen := h.header j hj
    change Viewed g n (projectedMemory layout n s.mem) _
    rw [Viewed,projected_read seen.1,seen.2]
  have tag : Flag (decodeSite l base b sp) i u.mem :=
    fun _ yes => (p.run.view_header header yes).flag
  have start (good : u.reg 10 = 0) : (statusTest.step u).pc = base+132 := by
    rw [status_check u base pc,if_pos (show u.reg 10#5 = 0#64 from good)]
  have ctx : u.reg 26 = b.scratch := kept.trans a.ctx
  refine ⟨pc,code,start,?_,?_,?_⟩
  · change (statusTest.step u).reg 26 = _
    rw [status_check u base pc]
    exact ctx
  · intro d yes
    have empty : emptyMessage u = reset u.mem (u.reg 26) := by
      simp only [emptyMessage,reset,writePrefix,BitVec.add_assoc]
      rfl
    change fromFlag (flag (statusTest.step u)) = _
    rw [status_check u base pc]
    change fromFlag (flag u) = _
    rw [flag,empty,reset_flag,ctx]
    exact tag.select yes
  · intro good miss
    have ip := (message_effect _ base (start good)).1
    rw [if_neg miss] at ip
    exact ip

end Discv5.OnDatagram.RISCV64
