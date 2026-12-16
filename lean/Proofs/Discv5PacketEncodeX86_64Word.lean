import Proofs.Discv5PacketEncodeX86_64CryptoArgs

import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside)

def putWord (s : Cpu) (next addr value : Val) :=
  {s with rip := next, mem := s.mem.writeSize .q addr value}

def wordEA (r : GPR) (off : Val) : Ea := {base := some r,disp := off}

theorem store_dword {i j : Site} (rel : Relocations base p calls) (c : Cursor base calls i s)
    (fit : Region.Valid ⟨base,extent⟩) (op : Instr) (dst : GPR) (off addr value : Val) (len : Nat)
    (inst : (instructions base p)[i.val]! = op)
    (code : op = ⟨.mov .q (.mem (wordEA dst off)) (.imm value),len⟩ ∨
      ∃ src, op = ⟨.mov .q (.mem (wordEA dst off)) (.reg src),len⟩ ∧ s.regs.get src = value)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (address : s.regs.get dst + off = addr)
    (away : ∀ k < 8, ¬Region.Contains ⟨base,extent⟩ (addr + BitVec.ofNat 64 k)) :
    let t := putWord s (sitePC base j) addr value
    Path base s [(s,op)] t ∧ Cursor base calls j t := by
  have ea : (wordEA dst off).addr s (s.rip + BitVec.ofNat 64 len) = addr := by
    simpa [Ea.addr,Ea.offset,wordEA] using address
  have pc : s.rip + BitVec.ofNat 64 len = sitePC base j := by
    rw [c.pc,sitePC,BitVec.add_assoc,edge,sitePC]
  have effect : step op s = putWord s (sitePC base j) addr value := by
    rcases code with eq | ⟨src,eq,val⟩
    · rw [eq,Discv5.ENREndpoint.X86_64.step_storeImm _ _ _ _ c.live rfl,ea,pc]
      rfl
    · rw [eq,step_mov_mem_reg .q _ src c.live rfl,ea,pc]
      simp [putWord,Cpu.getReg,val]
  refine ⟨c.more rel inst effect (.done _),c.live,rfl,caller_preserved c.image fit ?_⟩
  intro a hit
  apply writeN_outside
  intro k hk eq
  apply away k hk
  rwa [← eq]

end Discv5.PacketEncode.X86_64
