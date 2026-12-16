import ImportedProofs.Discv5PacketEncode.RISCV64Preflight
import Proofs.Discv5PacketEncodeRISCV64Entry

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Stable view savedGpr)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Machine} {linked : LinkedImage} {base : Address} {p : Placement}

def initialArgs (p : Placement) (base : Address) (l : Layout) (s : Machine) (i : Input) :=
  inputs (pushState p s base 13) base l.head l.key l.dest l.message.base l.packet.base i.flag.toBitVec

def checkedState (linked : LinkedImage) (p : Placement) (base : Address) (l : Layout) (s : Machine) (i : Input) :=
  preflightState linked base (initialArgs p base l s i) i.flag.toBitVec l.recordCount
    (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)

def checkTrace (linked : LinkedImage) (p : Placement) (base : Address) (l : Layout) (s : Machine) (i : Input) :=
  entryTrace linked p s base l.head l.key l.dest l.message.base l.packet.base i.flag.toBitVec ++
    preflightTrace linked base (initialArgs p base l s i) i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)

theorem entry_contract (valid : l.Valid i) (entry : SaveEntry linked p s base (link s))
    (region : ∀ t, Frame p s t → RouteReady linked p t base (link s))
    (data : GuardInputs p s l.head l.key l.dest l.message.base l.packet.base i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)) :
    let t := checkedState linked p base l s i
    let result := l.statusChoice i
    BodyReplay linked base (link s) s (checkTrace linked p base l s i) t ∧
    t.regs.get? .PC = some (sitePC linked base (result.select 158 159 48)) ∧
    Routing (initialArgs p base l s i) t ∧
    result.guarantees (t.regs.get? .PC = some (sitePC linked base 158))
      (t.regs.get? .x10 = some 1#64) (WriteReady t) ∧
    l.Correct i result := by
  obtain ⟨first,start,frame,inputsReady⟩ := entry_path entry data
  obtain ⟨path,post⟩ := preflight_contract valid (region _ frame) start inputsReady
  exact ⟨first.append path,post⟩

end Discv5.PacketEncode.RISCV64
