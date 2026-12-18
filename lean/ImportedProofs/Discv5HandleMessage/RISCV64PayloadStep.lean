import ImportedProofs.Discv5HandleMessage.RISCV64CopyPorts

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open OnPong.RISCV64 (CopyMapping Contiguous)
open PacketEncode (SameBytes)

structure PayloadHost (p : Placement) (base : Address) (l : Layout) (code : Word → Prop) (initial s : Machine)
    (body : ByteArray) (offset : Nat) (tag : UInt8) : Prop where
  region : RegionReady p s base (link initial)
  canRead : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.plaintext.base + 16#64)
  read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.plaintext.base + 8#64)
  byte : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (inputStart l offset)
  grant : FillGrants p base (link initial) (encodedArea l).base (BitVec.ofNat 64 body.size) (beginState base l (body.size+1) offset tag s)
  aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1
  length : Contiguous p ((encodedArea l).base+16#64)
  cap : Contiguous p (encodedArea l).base
  off : Contiguous p ((encodedArea l).base+8#64)
  mapping : CopyMapping p (childPC base .copy) (payloadCall p base l s body offset tag) code

theorem Station.payload (here : Station p base l code initial s) (o : Origin p base l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg : s.regs.get? .x10 = some l.scratch.base)
    (input : Incoming l (ramView p s) plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (host : PayloadHost p base l code initial s body offset tag) :
    ∃ t xs, BodyReplay base (link initial) s (toBody base l offset) (payloadCall p base l s body offset tag) ∧
      Transferred p base l code ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall p base l s body offset tag) t xs ∧
      SameBytes (copied l (ramView p s) body) (ramView p t) l.scratch ∧
      Station p base l code initial t ∧ t.regs.get? .PC = some (sitePC base 37) ∧
      Tagged l tag t ∧ t.regs.get? .x19 = some ((encodedArea l).base) := by
  have space := here.payloadSpace o host.mapping
  obtain ⟨trace,t,xs,run,_,schedule,path,dataOut,kept,loc,label,ptr,sp⟩ :=
    start_body o.valid host.region pc arg input host.canRead size split
      host.read host.byte host.grant host.aligned host.length host.cap host.off space
  have frame := body_framed (base := base) o.valid o.free o.unique host.length host.cap host.off
    input split size.1 kept sp path
  have regs : Resident (payloadCall p base l s body offset tag) := by
    simp only [payloadCall,moveCall,fillState,bodyLengthState,bodyCapacityState,bodyOffsetState,
      capacityState,offsetValueState,copyBodyArgsState,beginState,tagState,bodyState,messageTagState,
      payloadBaseState,payloadOffsetState,headState,shortBodyState,branchState,countState,plainState]
    with_reducible
      repeat first | apply Resident.advance | apply Resident.call | apply Resident.store | apply Resident.write
    exact here.resident
  have post := here.next frame (regs.returned path.2.2.2.1)
  rw [schedule] at run
  exact ⟨t,xs,run,path,dataOut,post,loc,label,ptr⟩

end Discv5.HandleMessage.RISCV64
