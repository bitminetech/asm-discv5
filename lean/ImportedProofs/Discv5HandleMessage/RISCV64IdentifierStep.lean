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
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {rest : List Item} {q : Word} {id : ByteArray}

structure IdentifierHost (p : Placement) (base : Address) (l : Layout) (code : Word → Prop) (initial s : Machine)
    (q : Word) (id : ByteArray) : Prop where
  region : RegionReady p s base (link initial)
  length : CanStore p s base 65 (l.scratch.base+72#64)
  after : RegionReady p (setLengthState p base l.scratch.base (BitVec.ofNat 64 id.size) s) base (link initial)
  blank : CanStore p (setLengthState p base l.scratch.base (BitVec.ofNat 64 id.size) s) base 66 (l.scratch.base+64#64)
  high : OnPong.RISCV64.Contiguous p (l.scratch.base+72#64)
  low : OnPong.RISCV64.Contiguous p (l.scratch.base+64#64)
  staged : RegionReady p (blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s) base (link initial)
  read : ∀ t, Kept (blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s) t → t.mem = (blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s).mem → WordRead p t (q+8#64)
  aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1
  mapping : CopyMapping p (childPC base .copy) (identifierCall p base l s q id) code

theorem Station.identifier (here : Station p base l code initial s) (o : Origin p base l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (pc : s.regs.get? .PC = some (sitePC base 65))
    (held : Tagged l tag s)
    (input : Identifier l (ramView p s) q body id) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l (ramView p s) rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.regs.get? .x21 = some (q)) (len : s.regs.get? .x18 = some (BitVec.ofNat 64 id.size))
    (host : IdentifierHost p base l code initial s q id) :
    ∃ t xs, BodyReplay base (link initial) s (toIdentifier base l) (identifierCall p base l s q id) ∧
      Transferred p base l code (l.scratch.base+64) (OnPong.addr l (ramView p s) q) id.size (identifierCall p base l s q id) t xs ∧
      Stored l (ramView p t) body id rest ∧
      Station p base l code initial t ∧ t.regs.get? .PC = some (sitePC base 75) ∧
      Tagged l tag t := by
  have space := here.identifierSpace o host.mapping
  obtain ⟨trace,t,xs,run,_,schedule,path,dataOut,kept,loc,label,sp⟩ :=
    write_id o.valid held input small parsed data root field ptr len host.region pc
      host.length host.after host.blank o.unique host.high host.low host.staged host.read host.aligned space
  have frame := id_framed (base := base) o.valid o.free o.unique host.high host.low
    input size.2 small kept sp path
  have regs : Resident (identifierCall p base l s q id) := by
    simp only [identifierCall,moveCall,addressState,idDestState,idOffsetState,copyIdArgsState,
      blankState,clearIdState,setLengthState]
    with_reducible
      repeat first | apply Resident.advance | apply Resident.call | apply Resident.store | apply Resident.write
    exact here.resident
  have post := here.next frame (regs.returned path.2.2.2.1)
  have atRow := field.trans (data.first o.valid root).2.1
  rw [atRow] at schedule
  rw [schedule] at run
  exact ⟨t,xs,run,path,dataOut,post,loc,label⟩

end Discv5.HandleMessage.RISCV64
