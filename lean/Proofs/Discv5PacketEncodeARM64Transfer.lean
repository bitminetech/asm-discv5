import Proofs.Discv5PacketEncodeARM64Fixed

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

inductive Transfer where
  | copyIv | copyProtocol | copyNonce | copySource | copySignature | copyKey | copyRecord | copyIdNonce | storeSequence | copyMask | ctr | copyIvOut | copyMasked | gcm | copySealed
  deriving DecidableEq

def Transfer.site : Transfer → Site
  | .copyIv => 47
  | .copyProtocol => 50
  | .copyNonce => 58
  | .copySource => 67
  | .copySignature => 76
  | .copyKey => 79
  | .copyRecord => 84
  | .copyIdNonce => 88
  | .storeSequence => 91
  | .copyMask => 111
  | .ctr => 116
  | .copyIvOut => 123
  | .copyMasked => 126
  | .gcm => 141
  | .copySealed => 146

def Transfer.resume : Transfer → Site
  | .copyIv => 48
  | .copyProtocol => 51
  | .copyNonce => 59
  | .copySource => 68
  | .copySignature => 77
  | .copyKey => 80
  | .copyRecord => 85
  | .copyIdNonce => 89
  | .storeSequence => 92
  | .copyMask => 112
  | .ctr => 117
  | .copyIvOut => 124
  | .copyMasked => 127
  | .gcm => 142
  | .copySealed => 147

def Transfer.target (p : Children) : Transfer → Addr
  | .copyIv => p.copy
  | .copyProtocol => p.copy
  | .copyNonce => p.copy
  | .copySource => p.copy
  | .copySignature => p.copy
  | .copyKey => p.copy
  | .copyRecord => p.copy
  | .copyIdNonce => p.copy
  | .storeSequence => p.storeBE
  | .copyMask => p.copy
  | .ctr => p.ctr
  | .copyIvOut => p.copy
  | .copyMasked => p.copy
  | .gcm => p.gcm
  | .copySealed => p.copy

def Transfer.disp (base : Addr) (p : Children) (k : Transfer) :=
  k.target p - sitePC base k.site

def dispatchTo (s : State) (dest ret : Addr) :=
  (s.writeReg64 .lr ret).setPC dest

theorem transfer_path (k : Transfer) (rel : Relocations base p calls)
    (start : Cursor base calls k.site s) :
    Path base calls s [(s,.bl (k.disp base p))]
      (dispatchTo s (k.target p) (sitePC base k.resume)) := by
  have code : (instructions base p)[k.site.val]! = .bl (k.disp base p) := by
    cases k <;> rfl
  have edge : sitePC base k.site + 4#64 = sitePC base k.resume := by
    rw [sitePC,BitVec.add_assoc]
    cases k <;> rfl
  have effect : (program base calls).evalInst (.bl (k.disp base p)) s =
      dispatchTo s (k.target p) (sitePC base k.resume) := by
    change (s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+k.disp base p) = _
    rw [start.pc,edge,Transfer.disp,BitVec.add_comm (sitePC base k.site),BitVec.sub_add_cancel]
    rfl
  exact start.more rel code effect (.done _)

end Discv5.PacketEncode.ARM64
