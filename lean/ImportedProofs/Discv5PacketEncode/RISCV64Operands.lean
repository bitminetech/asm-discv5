import ImportedProofs.Discv5PacketEncode.RISCV64Rejected

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Stable view savedGpr)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Machine} {linked : LinkedImage} {base : Address} {p : Placement}

def Operands (t : Machine) (head dest key msg out flag : Address) : Prop :=
  t.regs.get? .x9 = some head ∧
  t.regs.get? .x18 = some dest ∧
  t.regs.get? .x19 = some key ∧
  t.regs.get? .x20 = some msg ∧
  t.regs.get? .x21 = some out ∧
  t.regs.get? .x22 = some flag

theorem routed_operands {u : Machine} (route : Routing (initialArgs p base l s i) u) :
    Operands u l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec := by
  obtain ⟨a,b,c,d,e,f,_⟩ := input_abi (pushState p s base 13) base l.head l.dest l.key
    l.message.base l.packet.base i.flag.toBitVec
  exact ⟨(route.keeps .x9 (by decide)).trans a,
    (route.keeps .x18 (by decide)).trans b,
    (route.keeps .x19 (by decide)).trans c,
    (route.keeps .x20 (by decide)).trans d,
    (route.keeps .x21 (by decide)).trans e,
    (route.keeps .x22 (by decide)).trans f⟩

theorem accepted_run (valid : l.Valid i) (entry : SaveEntry linked p s base (link s))
    (region : ∀ t, Frame p s t → RouteReady linked p t base (link s))
    (data : GuardInputs p s l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n) :
    let t := checkedState linked p base l s i
    BodyReplay linked base (link s) s (checkTrace linked p base l s i) t ∧
    t.regs.get? .PC = some (sitePC linked base 48) ∧
    Routing (initialArgs p base l s i) t ∧
    Operands t l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec ∧
    WriteReady t (BitVec.ofNat 64 h) (BitVec.ofNat 64 n) ∧ l.Correct i (.write h n) := by
  obtain ⟨path,next,route,verdict,correct⟩ := entry_contract valid entry region data
  rw [choice] at next verdict correct
  exact ⟨path,next,route,routed_operands route,verdict,correct⟩

end Discv5.PacketEncode.RISCV64
