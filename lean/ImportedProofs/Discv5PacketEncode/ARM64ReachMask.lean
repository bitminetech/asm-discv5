import ImportedProofs.Discv5PacketEncode.ARM64PlainPass
import ImportedProofs.Discv5PacketEncode.ARM64HeaderRun

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

structure AtBody (base : Address) (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (j : Site) (s : State) : Prop where
  host : HeaderHost base p l f text s
  pc : Cursor base calls j s
  regs : BodyRegisters s l i a
  stack : s.sp = f.workingSP

theorem reach_mask (copy : Equal Copy.ARM64.requirements)
    (store : Equal StoreBE.ARM64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (record : i.flag = 2 → l.recordUsed i)
    (rel : Relocations base p calls)
    (arch : f.isa = .arm64)
    (host : HeaderHost base p l f text s)
    (pc : Cursor base calls 43 s)
    (regs : BodyRegisters s l i a) (stack : s.sp = f.workingSP)
    (args : Arguments s.mem l i) :
    ∃ events mid block t,
      HeaderRun (HeaderBlock base p calls l f i a text) (headerOrder i.flag) s events mid ∧
      SupplyBlock base p calls l f i a .plain mid block t ∧
      Ambient s t ∧ BodyFrame l f text s.mem t.mem ∧
      AtBody base p calls l f i a text 112 t ∧ MaskReady t.mem l f i a := by
  have sizes := buffer_sizes w.valid ok
  obtain ⟨events,mid,header,_,atList,r1,sp1,keep1,frame1,host1,bytes⟩ :=
    header_run copy store w ok record rel host pc regs stack args
  obtain ⟨lists,atPlain,keep2,frame2,r2,sp2,slots⟩ :=
    init_lists w sizes rel atList host1.site arch r1 sp1 bytes
  have host2 := host1.transport keep2 frame2
  obtain ⟨t,tr,forward,called,args,stackQ,ret,host3,r3,sp3,keep3,frame3,result⟩ :=
    plain_pass copy w sizes arch rel host2 atPlain r2 sp2 slots
  exact ⟨events,mid,_,t,header,
    ⟨atList,r1,sp1,.copy (lists.append forward) called,rfl,
      copy_key base p (k := segmentTransfer .plain) args.1 args.2.1 args.2.2 stackQ _ tr⟩,
    (keep1.trans keep2).trans keep3,(frame1.join frame2).join frame3,
    ⟨host3,ret,r3,sp3⟩,result⟩

end Discv5.PacketEncode.ARM64
