import ImportedProofs.Discv5PacketEncode.RISCV64PlainPass
import ImportedProofs.Discv5PacketEncode.RISCV64HeaderRun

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

structure AtBody (linked : LinkedImage) (p : Placement) (base stop : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (j : SiteIndex) (s : Machine) : Prop where
  host : BodyHost linked p base stop l f i text s
  pc : s.regs.get? .PC = some (sitePC linked base j)
  regs : BodyRegisters s l i a
  stack : s.regs.get? .x2 = some f.workingSP

theorem reach_mask (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (record : i.flag = 2 → l.recordUsed i)
    (arch : f.isa = .riscv64)
    (host : BodyHost linked p base stop l f i text s)
    (pc : s.regs.get? .PC = some (sitePC linked base 48) ∧
    ImageMapped (view p s) base (image linked))
    (regs : BodyRegisters s l i a) (stack : s.regs.get? .x2 = some f.workingSP)
    (args : Arguments (ramView p s) l i) :
    ∃ events mid block t,
      HeaderRun (HeaderBlock linked p base stop l f i a text) (headerOrder i.flag) s events mid ∧
      SupplyBlock linked p base stop l f i a .plain mid block t ∧
      Ambient p s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      AtBody linked p base stop l f i a text 121 t ∧ MaskReady (ramView p t) l f i a := by
  have sizes := buffer_sizes w.valid ok
  obtain ⟨events,mid,header,_,atList,r1,sp1,keep1,frame1,_,bytes⟩ :=
    header_run copy store w ok record host.words.host pc regs stack args
  have host1 := host.transport keep1 frame1
  obtain ⟨lists,atPlain,keep2,frame2,r2,sp2,_,slots⟩ :=
    init_lists w sizes atList.1 host1.words arch r1 sp1 bytes
  have host2 := host1.transport keep2 frame2
  have len := mask_list_length (linked := linked) (p := p) (base := base)
    (s := aadListState linked p mid base l.head (BitVec.ofNat 64 (clear i a).size)) f.workingSP (BitVec.ofNat 64 (clear i a).size)
  obtain ⟨t,tr,forward,called,args,stackQ,ret,host3,r3,sp3,keep3,frame3,result⟩ :=
    plain_pass copy w sizes arch host2 atPlain r2 sp2 len slots
  exact ⟨events,mid,_,t,header,
    ⟨atList.1,r1,sp1,.copy (lists.append forward) called,rfl,
      copy_key linked base (k := segmentTransfer .plain) args.1 args.2.1 args.2.2 stackQ _ tr⟩,
    (keep1.trans keep2).trans keep3,(frame1.join frame2).join frame3,
    ⟨host3,ret,r3,sp3⟩,result⟩

end Discv5.PacketEncode.RISCV64
