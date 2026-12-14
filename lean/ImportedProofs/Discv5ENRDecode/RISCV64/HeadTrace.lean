import ImportedProofs.Discv5ENRDecode.RISCV64.Plan

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt)

variable {linked : LinkedImage} {s t u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

theorem Executed.path132 (e : Executed linked u .at132 v)
    (pc : u.pc = linkedAddress linked + 132#64) :
    Follows linked u (plan132 linked) v := by
  apply e.follows rfl
  rw [trace132, pc]
  simp [plan132, BitVec.add_assoc]

theorem Executed.path138 (e : Executed linked u .at138 v)
    (pc : u.pc = linkedAddress linked + 138#64) (row : u.reg 21#5 = rowBase s 0) :
    Follows linked u (plan138 linked s) v := by
  apply e.follows rfl
  rw [trace138, row, pc]
  simp [plan138, BitVec.add_assoc]

theorem Executed.path152 (e : Executed linked u .at152 v)
    (pc : u.pc = linkedAddress linked + 152#64) (row : u.reg 28#5 = rowBase s 1) :
    Follows linked u (plan152 linked s) v := by
  apply e.follows rfl
  rw [trace152, row, pc]
  simp [plan152, BitVec.add_assoc]

theorem Executed.path164 (e : Executed linked u .at164 v)
    (pc : u.pc = linkedAddress linked + 164#64) (sp : u.reg 2#5 = frameBase s) :
    Follows linked u (plan164 linked s) v := by
  apply e.follows rfl
  rw [trace164, sp, pc]
  simp [plan164, BitVec.add_assoc]

theorem Executed.path172 (e : Executed linked u .at172 v)
    (pc : u.pc = linkedAddress linked + 172#64) (row : u.reg 21#5 = rowBase s 0) :
    Follows linked u (plan172 linked s) v := by
  apply e.follows rfl
  rw [trace172, row, pc]
  simp [plan172, BitVec.add_assoc]

theorem Executed.path186 (e : Executed linked u .at186 v)
    (pc : u.pc = linkedAddress linked + 186#64) (row : u.reg 28#5 = rowBase s 2) :
    Follows linked u (plan186 linked s) v := by
  apply e.follows rfl
  rw [trace186, row, pc]
  simp [plan186, BitVec.add_assoc]

theorem Executed.path202 (e : Executed linked u .at202 v)
    (pc : u.pc = linkedAddress linked + 202#64) :
    Follows linked u (plan202 linked) v := by
  apply e.follows rfl
  rw [trace202, pc]
  simp [plan202]

theorem Executed.path206 (e : Executed linked u .at206 v)
    (pc : u.pc = linkedAddress linked + 206#64) (p : Addr) (pointer : u.reg 6#5 = p) :
    Follows linked u (plan206 linked p) v := by
  apply e.follows rfl
  rw [trace206, pointer, pc]
  simp [plan206, BitVec.add_assoc]

theorem Executed.path214 (e : Executed linked u .at214 v)
    (pc : u.pc = linkedAddress linked + 214#64) :
    Follows linked u (plan214 linked) v := by
  apply e.follows rfl
  rw [trace214, pc]
  simp [plan214, BitVec.add_assoc]

theorem root_events (p : Parsed linked s input size u)
    (decoded : Discv5.RLPDecode.reference .enr input.bytes = .ok rows) :
    Block.at102.trace linked u ++ Block.at106.trace linked (Block.at102.out linked u) =
      (plan102 linked +++ plan106 linked s).obs := by
  obtain ⟨pc, items, _⟩ := p.accepted decoded
  obtain ⟨_, regs, mem⟩ := parser_branch_shape linked u
  have t : Table s u rows := ⟨items, p.table⟩
  have eq : (Block.at102.out linked u).reg 18#5 + 480#64 = (tableRegion s).base := by
    rw [regs, show u.reg 18#5 = s.reg 11 from p.scratch]
    rfl
  have first : Block.at102.trace linked u = (plan102 linked).obs := by
    simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_width, Op.accesses, p.pc, plan102]
  rw [first, trace106, eq, mem, t.head.1, pc]
  simp [Plan.join, plan106, BitVec.add_assoc]

end Discv5.ENRDecode.RISCV64
