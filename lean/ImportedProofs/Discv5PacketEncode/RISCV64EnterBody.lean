import ImportedProofs.Discv5PacketEncode.RISCV64PrologueFrame
import ImportedProofs.Discv5PacketEncode.RISCV64ReachMask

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

theorem enter_body (w : Workspace l f i text)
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
      AtBody linked p base (link s) l f i a text 48 t := by
  let t := checkedState linked p base l s i
  obtain ⟨run,pc,route,refs,lengths,correct⟩ :=
    accepted_run w.valid entry region data choice
  obtain ⟨sp,stable⟩ := checked_stack w arch ptr entry host.words.host.current.site.unique route
  obtain ⟨a,ok,s1,s2,reference,_,_,record⟩ := correct
  subst h
  subst n
  obtain ⟨head,dest,key,message,out,flag⟩ := refs
  have regs : BodyRegisters t l i a :=
    ⟨head,dest,key,message,out,flag,lengths.1,lengths.2⟩
  exact ⟨run,route,stable,stable.arguments w input,a,ok,rfl,rfl,reference,record,
    host,pc,regs,sp⟩

end Discv5.PacketEncode.RISCV64
