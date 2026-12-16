import Proofs.Discv5PacketEncodeRISCV64Sizing

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s : Machine}

def preflightSite (flag n message cap : Address) : SiteIndex :=
  landing 158 159 (fun _ _ => 48) flag n message cap

def preflightState (linked : LinkedImage) (base : Address) (s : Machine) (flag n message cap : Address) :=
  let t := authState linked base s flag n
  match authWord flag n with
  | none => t
  | some len => sizingState linked base t flag len message cap

def preflightTrace (linked : LinkedImage) (base : Address) (s : Machine) (flag n message cap : Address) :=
  let first := authTrace linked base s flag n
  match authWord flag n with
  | none => first
  | some len => first ++ sizingTrace linked base (authState linked base s flag n) flag len message cap

structure Preflight (p : Placement) (s : Machine) (head msg out flag n message cap : Address) : Prop where
  initial : s.regs.get? .x5 = some 32#64
  code : s.regs.get? .x22 = some flag
  header : s.regs.get? .x9 = some head
  source : s.regs.get? .x20 = some msg
  output : s.regs.get? .x21 = some out
  readCount : flag = 2#64 → ∀ t, Routing s t → WordRead p t (head+216#64)
  loadCount : flag = 2#64 → mappedBytes (view p s) (head+216#64) 8 = n
  readMsg : flag ≠ 1#64 → ∀ t, Routing s t → WordRead p t (msg+16#64)
  loadMsg : flag ≠ 1#64 → mappedBytes (view p s) (msg+16#64) 8 = message
  readCap : ∀ t, Routing s t → WordRead p t out
  loadCap : mappedBytes (view p s) out 8 = cap

theorem preflight_path (region : RouteReady linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 23))
    {head msg out flag n message cap : Address} (data : Preflight p s head msg out flag n message cap) :
    let u := preflightState linked base s flag n message cap
    BodyReplay linked base stop s (preflightTrace linked base s flag n message cap) u ∧
    u.regs.get? .PC = some (sitePC linked base (preflightSite flag n message cap)) ∧ Routing s u := by
  let t := authState linked base s flag n
  obtain ⟨first,cursor,prior⟩ := auth_path region pc data.code data.header data.readCount data.loadCount
  cases accepted : authWord flag n with
  | none =>
    simp only [preflightTrace,preflightState,preflightSite,landing,accepted] at cursor ⊢
    exact ⟨first,cursor,prior⟩
  | some len =>
    rw [accepted] at cursor
    have ready : t.regs.get? .PC = some (sitePC linked base 33) := cursor
    have size : t.regs.get? .x5 = some len := auth_value linked base s flag n data.initial accepted
    obtain ⟨body,last,result⟩ := sizing_path region prior ready data.code size data.source data.output
      data.readMsg data.loadMsg data.readCap data.loadCap
    simp only [preflightTrace,preflightState,preflightSite,landing,accepted]
    exact ⟨first.append body,last,result⟩

end Discv5.PacketEncode.RISCV64
