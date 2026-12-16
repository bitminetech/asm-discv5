import Proofs.Discv5PacketEncodeX86_64Fixed

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

inductive Transfer where
  | copyIv | copyProtocol | copyNonce | copySource | copySignature | copyKey | copyRecord | copyIdNonce | storeSequence | copyMask | ctr | copyIvOut | copyMasked | gcm | copySealed
  deriving DecidableEq

def Transfer.site : Transfer → Site
  | .copyIv => 44
  | .copyProtocol => 48
  | .copyNonce => 55
  | .copySource => 68
  | .copySignature => 76
  | .copyKey => 80
  | .copyRecord => 85
  | .copyIdNonce => 89
  | .storeSequence => 93
  | .copyMask => 109
  | .ctr => 114
  | .copyIvOut => 121
  | .copyMasked => 126
  | .gcm => 139
  | .copySealed => 143

def Transfer.resume : Transfer → Site
  | .copyIv => 45
  | .copyProtocol => 49
  | .copyNonce => 56
  | .copySource => 69
  | .copySignature => 77
  | .copyKey => 81
  | .copyRecord => 86
  | .copyIdNonce => 90
  | .storeSequence => 94
  | .copyMask => 110
  | .ctr => 115
  | .copyIvOut => 122
  | .copyMasked => 127
  | .gcm => 140
  | .copySealed => 144

def Transfer.target (p : Children) : Transfer → Val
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

def Transfer.disp (base : Val) (p : Children) (k : Transfer) :=
  k.target p - sitePC base k.resume

def dispatchTo (s : Cpu) (dest ret : Val) :=
  (s.push .q ret).setRip dest

theorem transfer_path (k : Transfer) (rel : Relocations base p calls)
    (start : Cursor base calls k.site s) (allowed : canonical (k.target p) = true) :
    Path base s [(s,⟨.call (.rel (k.disp base p)),5⟩)]
      (dispatchTo s (k.target p) (sitePC base k.resume)) := by
  have code : (instructions base p)[k.site.val]! = ⟨.call (.rel (k.disp base p)),5⟩ := by
    cases k <;> rfl
  have edge : s.rip + 5#64 = sitePC base k.resume := by
    rw [start.pc,sitePC,BitVec.add_assoc]
    cases k <;> rfl
  have dest : s.rip + 5#64 + k.disp base p = k.target p := by
    rw [edge,Transfer.disp,BitVec.add_comm,BitVec.sub_add_cancel]
  have effect := Discv5.Bucket.X86_64.call_effect s (k.disp base p) start.live (by rw [dest,allowed])
  rw [dest,edge] at effect
  exact start.more rel code effect (.done _)

end Discv5.PacketEncode.X86_64
