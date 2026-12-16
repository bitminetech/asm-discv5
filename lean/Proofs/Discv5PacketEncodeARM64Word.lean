import Proofs.Discv5PacketEncodeARM64CryptoArgs

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

open Discv5.Bucket.ARM64 (write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_perm writeBytes_outside)

def putWord (s : State) (addr value : Addr) :=
  (s.setMem (s.mem.write64 addr value)).advancePC

theorem store_dword {i j : Site} (rel : Relocations base p calls) (c : Cursor base calls i s)
    (fit : Region.Valid ⟨base,624⟩) (src dst : Reg) (off addr value : Addr)
    (inst : (instructions base p)[i.val]! = .str .X64 src (.Offset dst off))
    (edge : BitVec.ofNat 64 (4*i.val) + 4#64 = BitVec.ofNat 64 (4*j.val))
    (align : s.spAligned = true)
    (address : s.readReg64 dst + off = addr) (val : s.readReg64 src = value)
    (grant : s.mem.canWrite addr 8 = true)
    (away : ∀ k < 8, ¬Region.Contains ⟨base,624⟩ (addr + BitVec.ofNat 64 k)) :
    let t := putWord s addr value
    Path base calls s [(s,.str .X64 src (.Offset dst off))] t ∧ Cursor base calls j t := by
  have effect : (program base calls).evalInst (.str .X64 src (.Offset dst off)) s =
      putWord s addr value := by
    cases dst <;> simp [Program.evalInst,execInstWithSvc,checkAddrSPAligned,
      checkRegSPAligned,AddrMode.baseReg,evalAddrMode,align,address,grant,val,
      Memory.writeSized,putWord]
  refine ⟨c.more rel inst effect (.done _),c.live,?_,?_⟩
  · change s.pc + 4#64 = _
    rw [c.pc,sitePC,BitVec.add_assoc,edge,sitePC]
  · change ImageLoaded base calls (s.mem.write64 addr value)
    rw [write64_bytes]
    refine caller_preserved c.image fit (fun a => writeBytes_perm _ _ a _) ?_
    intro a hit
    apply writeBytes_outside
    rintro ⟨k,hk,eq⟩
    apply away k hk
    rwa [← eq]

end Discv5.PacketEncode.ARM64
