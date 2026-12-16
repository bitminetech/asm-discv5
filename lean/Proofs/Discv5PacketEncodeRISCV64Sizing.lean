import Proofs.Discv5PacketEncodeRISCV64Capacity
import Models.Discv5PacketEncodeLanding

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 42000
set_option maxHeartbeats 3500000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s t : Machine}

def bytesNeeded (flag len message : Address) := wireTotal flag (len+39#64) message

def sizingState (linked : LinkedImage) (base : Address) (t : Machine) (flag len message cap : Address) :=
  let a := headerState linked base t len flag
  let b := totalState a base flag (len+39#64) message
  let total := bytesNeeded flag len message
  let c := limitState linked base b total
  if 1280#64 < total then c else capacityState linked base c cap total

def sizingTrace (linked : LinkedImage) (base : Address) (t : Machine) (flag len message cap : Address) :=
  let a := headerState linked base t len flag
  let b := totalState a base flag (len+39#64) message
  let total := bytesNeeded flag len message
  let c := limitState linked base b total
  let first := headerTrace linked base t len ++ (totalTrace linked a base flag message ++ limitTrace linked base b)
  if 1280#64 < total then first else first ++ capacityTrace linked base c cap

def sizingSite (total cap : Address) : SiteIndex :=
  if 1280#64 < total then 158 else capacitySite cap total

theorem Routing.view_eq (prior : Routing s t) (p : Placement) : view p t = view p s := by
  unfold view
  rw [prior.memory]

theorem sizing_path (region : RouteReady linked p s base stop) (prior : Routing s t)
    {flag len msg out message cap : Address}
    (pc : t.regs.get? .PC = some (sitePC linked base 33))
    (code : s.regs.get? .x22 = some flag)
    (auth : t.regs.get? .x5 = some len)
    (source : s.regs.get? .x20 = some msg)
    (output : s.regs.get? .x21 = some out)
    (readMsg : flag ≠ 1#64 → ∀ u, Routing s u → WordRead p u (msg+16#64))
    (loadMsg : flag ≠ 1#64 → mappedBytes (view p s) (msg+16#64) 8 = message)
    (readCap : ∀ u, Routing s u → WordRead p u out)
    (loadCap : mappedBytes (view p s) out 8 = cap) :
    let u := sizingState linked base t flag len message cap
    BodyReplay linked base stop t (sizingTrace linked base t flag len message cap) u ∧
    u.regs.get? .PC = some (sitePC linked base (sizingSite (bytesNeeded flag len message) cap)) ∧
    Routing s u := by
  let a := headerState linked base t len flag
  let b := totalState a base flag (len+39#64) message
  let total := bytesNeeded flag len message
  let c := limitState linked base b total
  obtain ⟨ha,ca,pa⟩ := header_path region prior pc code auth
  have size : a.regs.get? .x24 = some (len+39#64) := (header_result linked base t len flag).2.1
  have load : flag ≠ 1#64 → mappedBytes (view p a) (msg+16#64) 8 = message := by
    rw [pa.view_eq]; exact loadMsg
  obtain ⟨hb,cb,pb⟩ := total_path region pa ca source size readMsg load
  have needed : b.regs.get? .x24 = some total := (total_result a base flag _ message size).1
  obtain ⟨hc,cc,pc'⟩ := limit_path region pb cb needed
  dsimp only [total] at cc
  by_cases tooLong : 1280#64 < bytesNeeded flag len message
  · simp only [sizingTrace,sizingState,sizingSite,if_pos tooLong] at cc ⊢
    exact ⟨ha.append (hb.append hc),cc,pc'⟩
  simp only [sizingTrace,sizingState,sizingSite,if_neg tooLong] at cc ⊢
  have delivered : c.regs.get? .x24 = some total :=
    (limit_result linked base b total).1.trans needed
  have current : mappedBytes (view p c) out 8 = cap := by rw [pc'.view_eq]; exact loadCap
  obtain ⟨hd,cd,pd⟩ := capacity_path region pc' cc output delivered readCap current
  exact ⟨(ha.append (hb.append hc)).append hd,cd,pd⟩

end Discv5.PacketEncode.RISCV64
