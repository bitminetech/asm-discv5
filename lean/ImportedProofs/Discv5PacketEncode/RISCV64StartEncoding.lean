import ImportedProofs.Discv5PacketEncode.RISCV64EnterBody

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

theorem start_encoding (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (w : Workspace l f i text)
    (arch : f.isa = .riscv64) (ptr : f.sp = stackPointer s)
    (entry : SaveEntry linked p s base (link s))
    (region : ∀ t, Frame p s t → RouteReady linked p t base (link s))
    (data : GuardInputs p s l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n)
    (input : Arguments (ramView p s) l i)
    (host : BodyHost linked p base (link s) l f i text (checkedState linked p base l s i)) :
    let t := checkedState linked p base l s i
    BodyReplay linked base (link s) s (checkTrace linked p base l s i) t ∧
    Routing (initialArgs p base l s i) t ∧
    StackChanges l f text (ramView p s) (ramView p t) ∧ Arguments (ramView p t) l i ∧
    ∃ a, prepare i = .ok a ∧ h = (clear i a).size ∧ n = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧ (i.flag = 2 → l.recordUsed i) ∧
      ∃ events mid block u,
        HeaderRun (HeaderBlock linked p base (link s) l f i a text) (headerOrder i.flag) t events mid ∧
        SupplyBlock linked p base (link s) l f i a .plain mid block u ∧
        Ambient p t u ∧ BodyFrame l f text (ramView p t) (ramView p u) ∧
        AtBody linked p base (link s) l f i a text 121 u ∧ MaskReady (ramView p u) l f i a := by
  obtain ⟨run,route,stable,args,a,ok,s₁,s₂,reference,record,initial⟩ :=
    enter_body w arch ptr entry region data choice input host
  refine ⟨run,route,stable,args,a,ok,s₁,s₂,reference,record,?_⟩
  exact reach_mask copy store w ok record arch initial.host
    ⟨initial.pc,initial.host.words.ready.loaded⟩ initial.regs initial.stack args

end Discv5.PacketEncode.RISCV64
