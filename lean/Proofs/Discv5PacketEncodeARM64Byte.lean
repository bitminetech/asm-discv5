import Proofs.Discv5PacketEncodeARM64Resume

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

open Discv5.Baseline

def putByte (s : State) (value : BitVec 8) :=
  ((s.setMem (s.mem.write8 (s.readReg64 .x0) value)).writeReg64 .x0
    (s.readReg64 .x0 + 1)).advancePC

theorem store_byte {i j : Site} (rel : Relocations base p calls) (c : Cursor base calls i s)
    (fit : Region.Valid ⟨base,624⟩) (r : Reg)
    (op : (instructions base p)[i.val]! = .str .B8 r (.PostIndex .x0 1))
    (edge : BitVec.ofNat 64 (4*i.val) + 4#64 = BitVec.ofNat 64 (4*j.val))
    (grant : s.mem.canWrite (s.readReg64 .x0) 1 = true)
    (outside : ¬Region.Contains ⟨base,624⟩ (s.readReg64 .x0)) :
    let t := putByte s ((s.readReg64 r).truncate 8)
    Path base calls s [(s,.str .B8 r (.PostIndex .x0 1))] t ∧ Cursor base calls j t := by
  have effect : (program base calls).evalInst (.str .B8 r (.PostIndex .x0 1)) s =
      putByte s ((s.readReg64 r).truncate 8) := by
    change s.mem.canWrite (s.regs.read 0#5) 1 = true at grant
    simp [Program.evalInst,execInstWithSvc,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,evalAddrMode,grant,Memory.writeSized,State.readReg64,putByte]
  refine ⟨c.more rel op effect (.done _),c.live,?_,?_⟩
  · change s.pc + 4#64 = _
    rw [c.pc,sitePC,BitVec.add_assoc,edge,sitePC]
  · apply caller_preserved c.image fit
    · exact fun a => Discv5.StoreBE.ARM64.write8_perm _ _ a _
    · intro a hit
      have diff : a ≠ s.readReg64 .x0 := fun eq => outside (eq ▸ hit)
      change (s.mem.write8 (s.readReg64 .x0) ((s.readReg64 r).truncate 8)).cells a = _
      simp [Memory.write8,diff]

theorem store_value (s : State) (b : BitVec 8) :
    let t := putByte s b
    t.readReg64 .x0 = s.readReg64 .x0 + 1 ∧ t.mem.read8 (s.readReg64 .x0) = b ∧
    (∀ a, a ≠ s.readReg64 .x0 → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) := by
  refine ⟨rfl,?_,?_,fun a => Discv5.StoreBE.ARM64.write8_perm _ _ a _⟩
  · change (s.mem.write8 (s.readReg64 .x0) b).read8 (s.readReg64 .x0) = b
    simp [Memory.read8,Memory.write8]
  · intro a diff
    change (s.mem.write8 (s.readReg64 .x0) b).cells a = _
    simp [Memory.write8,diff]

end Discv5.PacketEncode.ARM64
