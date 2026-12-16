import ImportedProofs.Discv5PacketEncode.X86_64PlainPass
import ImportedProofs.Discv5PacketEncode.X86_64HeaderRun

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

structure AtBody (base : Address) (p : Children) (calls : CallWords) (g : Grants)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (j : Site) (s : Cpu) : Prop where
  host : HeaderHost base p g l f text s
  pc : Cursor base calls j s
  regs : BodyRegisters s l i
  stack : s.regs.rsp = f.workingSP
  lengths : Lengths s i a

theorem reach_mask (copy : Equal Copy.X86_64.requirements)
    (store : Equal StoreBE.X86_64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (record : i.flag = 2 → l.recordUsed i)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64) (canon : ∀ k, canonical (sitePC base k) = true)
    (host : HeaderHost base p g l f text s)
    (pc : Cursor base calls 41 s)
    (regs : BodyRegisters s l i) (stack : s.regs.rsp = f.workingSP)
    (lengths : Lengths s i a)
    (args : Arguments (byteView s.mem) l i) :
    ∃ events mid block t,
      HeaderRun (HeaderBlock base p calls g l f i a text) (headerOrder i.flag) s events mid ∧
      SupplyBlock base p calls g l f i a .plain mid block t ∧
      Ambient s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      AtBody base p calls g l f i a text 110 t ∧ MaskReady (byteView t.mem) l f i a := by
  have sizes := buffer_sizes w.valid ok
  obtain ⟨events,mid,header,_,atList,r1,sp1,len1,keep1,frame1,host1,bytes⟩ :=
    header_run copy store w ok record rel arch canon host pc regs stack lengths args
  obtain ⟨lists,atPlain,keep2,frame2,r2,sp2,len2,slots⟩ :=
    init_lists w sizes rel atList host1.site arch r1 sp1 len1 bytes
  have host2 := host1.transport keep2 frame2
  have len := mask_length mid base
  rw [len1.1] at len
  obtain ⟨t,tr,forward,called,args,stackQ,ret,host3,r3,sp3,len3,keep3,frame3,result⟩ :=
    plain_pass copy w sizes arch rel host2 atPlain r2 sp2 len2 len slots
  exact ⟨events,mid,_,t,header,
    ⟨atList,r1,sp1,.copy (lists.append forward) called,rfl,
      copy_key base p (k := segmentTransfer .plain) args.1 args.2.1 args.2.2 stackQ _ tr⟩,
    (keep1.trans keep2).trans keep3,(frame1.join frame2).join frame3,
    ⟨host3,ret,r3,sp3,len3⟩,result⟩

end Discv5.PacketEncode.X86_64
