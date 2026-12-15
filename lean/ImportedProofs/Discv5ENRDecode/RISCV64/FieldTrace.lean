import ImportedProofs.Discv5ENRDecode.RISCV64.FieldPlan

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
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)
variable {prev key : Record} {wire : ByteArray}

open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {value : Record} {a : Addr} {p q : Plan} {t : CPU} {i : Nat}

theorem selected444 (run : Executed linked u .at444 (Block.at444.out linked u))
    (pc : u.pc = linkedAddress linked + 444#64)
    (ptr : u.reg 30#5 = a) (keys : u.reg 15#5 = keysBase linked) :
    Selected linked u (plan444 linked a) (Block.at444.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values444 linked u).2.1,
    fun r h5 _ h14 _ => kept444 linked u r h5 h14⟩
  rw [trace444, pc, ptr, keys]
  simp [plan444, BitVec.add_assoc]

theorem selected466 (run : Executed linked u .at466 (Block.at466.out linked u))
    (pc : u.pc = linkedAddress linked + 466#64) :
    Selected linked u (plan466 linked) (Block.at466.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values466 linked u).2.1,
    fun r _ _ _ h17 => kept466 linked u r h17⟩
  rw [trace466, pc]
  simp [plan466, BitVec.add_assoc]

theorem selected472 (run : Executed linked u .at472 (Block.at472.out linked u))
    (pc : u.pc = linkedAddress linked + 472#64)
    (ptr : u.reg 6#5 = a) (keys : u.reg 15#5 = keysBase linked) :
    Selected linked u (plan472 linked a) (Block.at472.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values472 linked u).2.1,
    fun r _ h13 h14 _ => kept472 linked u r h13 h14⟩
  rw [trace472, pc, ptr, keys]
  simp [plan472, BitVec.add_assoc]

theorem selected498 (run : Executed linked u .at498 (Block.at498.out linked u))
    (pc : u.pc = linkedAddress linked + 498#64)
    (keys : u.reg 15#5 = keysBase linked) :
    Selected linked u (plan498 linked) (Block.at498.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values498 linked u).2.1,
    fun r _ _ h14 _ => kept498 linked u r h14⟩
  rw [trace498, pc, keys]
  simp [plan498, BitVec.add_assoc]

theorem selected506 (run : Executed linked u .at506 (Block.at506.out linked u))
    (pc : u.pc = linkedAddress linked + 506#64) :
    Selected linked u (plan506 linked) (Block.at506.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values506 linked u).2.1,
    fun r _ _ _ h17 => kept506 linked u r h17⟩
  rw [trace506, pc]
  simp [plan506, BitVec.add_assoc]

theorem selected538 (run : Executed linked u .at538 (Block.at538.out linked u))
    (pc : u.pc = linkedAddress linked + 538#64) :
    Selected linked u (plan538 linked) (Block.at538.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values538 linked u).2.1,
    fun r _ _ _ h17 => kept538 linked u r h17⟩
  rw [trace538, pc]
  simp [plan538, BitVec.add_assoc]

theorem selected544 (run : Executed linked u .at544 (Block.at544.out linked u))
    (pc : u.pc = linkedAddress linked + 544#64)
    (ptr : u.reg 30#5 = a) (keys : u.reg 15#5 = keysBase linked) :
    Selected linked u (plan544 linked a) (Block.at544.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values544 linked u).2.1,
    fun r h5 _ h14 _ => kept544 linked u r h5 h14⟩
  rw [trace544, pc, ptr, keys]
  simp [plan544, BitVec.add_assoc]

theorem selected576 (run : Executed linked u .at576 (Block.at576.out linked u))
    (pc : u.pc = linkedAddress linked + 576#64) :
    Selected linked u (plan576 linked) (Block.at576.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values576 linked u).2.1,
    fun r h5 _ _ _ => kept576 linked u r h5⟩
  rw [trace576, pc]
  simp [plan576, BitVec.add_assoc]

theorem selected582 (run : Executed linked u .at582 (Block.at582.out linked u))
    (pc : u.pc = linkedAddress linked + 582#64) :
    Selected linked u (plan582 linked) (Block.at582.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values582 linked u).2,
    fun r _ _ _ _ => kept582 linked u r⟩
  rw [trace582, pc]
  rfl

theorem selected586 (run : Executed linked u .at586 (Block.at586.out linked u))
    (pc : u.pc = linkedAddress linked + 586#64)
    (ptr : u.reg 6#5 = a) :
    Selected linked u (plan586 linked a) (Block.at586.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values586 linked u).2.1,
    fun r h5 _ _ _ => kept586 linked u r h5⟩
  rw [trace586, pc, ptr]
  simp [plan586, BitVec.add_assoc]

theorem selected620 (run : Executed linked u .at620 (Block.at620.out linked u))
    (pc : u.pc = linkedAddress linked + 620#64)
    (keys : u.reg 15#5 = keysBase linked) :
    Selected linked u (plan620 linked) (Block.at620.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values620 linked u).2.1,
    fun r _ _ h14 _ => kept620 linked u r h14⟩
  rw [trace620, pc, keys]
  simp [plan620, BitVec.add_assoc]

theorem selected628 (run : Executed linked u .at628 (Block.at628.out linked u))
    (pc : u.pc = linkedAddress linked + 628#64) :
    Selected linked u (plan628 linked) (Block.at628.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values628 linked u).2.1,
    fun r _ _ _ h17 => kept628 linked u r h17⟩
  rw [trace628, pc]
  simp [plan628, BitVec.add_assoc]

theorem selected660 (run : Executed linked u .at660 (Block.at660.out linked u))
    (pc : u.pc = linkedAddress linked + 660#64) :
    Selected linked u (plan660 linked) (Block.at660.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values660 linked u).2.1,
    fun r _ _ _ h17 => kept660 linked u r h17⟩
  rw [trace660, pc]
  simp [plan660, BitVec.add_assoc]

theorem selected666 (run : Executed linked u .at666 (Block.at666.out linked u))
    (pc : u.pc = linkedAddress linked + 666#64)
    (ptr : u.reg 30#5 = a) (keys : u.reg 15#5 = keysBase linked) :
    Selected linked u (plan666 linked a) (Block.at666.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values666 linked u).2.1,
    fun r h5 _ h14 _ => kept666 linked u r h5 h14⟩
  rw [trace666, pc, ptr, keys]
  simp [plan666, BitVec.add_assoc]

theorem selected708 (run : Executed linked u .at708 (Block.at708.out linked u))
    (pc : u.pc = linkedAddress linked + 708#64) :
    Selected linked u (plan708 linked) (Block.at708.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values708 linked u).2.1,
    fun r h5 _ _ _ => kept708 linked u r h5⟩
  rw [trace708, pc]
  simp [plan708, BitVec.add_assoc]

theorem selected714 (run : Executed linked u .at714 (Block.at714.out linked u))
    (pc : u.pc = linkedAddress linked + 714#64) :
    Selected linked u (plan714 linked) (Block.at714.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values714 linked u).2,
    fun r _ _ _ _ => kept714 linked u r⟩
  rw [trace714, pc]
  rfl

theorem selected718 (run : Executed linked u .at718 (Block.at718.out linked u))
    (pc : u.pc = linkedAddress linked + 718#64)
    (ptr : u.reg 6#5 = a) :
    Selected linked u (plan718 linked a) (Block.at718.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values718 linked u).2.1,
    fun r h5 _ _ _ => kept718 linked u r h5⟩
  rw [trace718, pc, ptr]
  simp [plan718, BitVec.add_assoc]

theorem selected752 (run : Executed linked u .at752 (Block.at752.out linked u))
    (pc : u.pc = linkedAddress linked + 752#64) :
    Selected linked u (plan752 linked) (Block.at752.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values752 linked u).2.1,
    fun r _ _ _ h17 => kept752 linked u r h17⟩
  rw [trace752, pc]
  simp [plan752, BitVec.add_assoc]

theorem selected758 (run : Executed linked u .at758 (Block.at758.out linked u))
    (pc : u.pc = linkedAddress linked + 758#64) :
    Selected linked u (plan758 linked) (Block.at758.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values758 linked u).2.1,
    fun r h5 _ _ _ => kept758 linked u r h5⟩
  rw [trace758, pc]
  rfl

theorem selected760 (run : Executed linked u .at760 (Block.at760.out linked u))
    (pc : u.pc = linkedAddress linked + 760#64)
    (ptr : u.reg 30#5 = a) (keys : u.reg 15#5 = keysBase linked) (idx : u.reg 5#5 = BitVec.ofNat 64 i) :
    Selected linked u (plan760 linked a i) (Block.at760.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values760 linked u).2.1,
    fun r _ h13 h14 _ => kept760 linked u r h13 h14⟩
  rw [trace760, pc, ptr, keys, idx]
  simp [plan760, BitVec.add_assoc]

theorem selected780 (run : Executed linked u .at780 (Block.at780.out linked u))
    (pc : u.pc = linkedAddress linked + 780#64) :
    Selected linked u (plan780 linked) (Block.at780.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values780 linked u).2.1,
    fun r h5 _ _ h17 => kept780 linked u r h5 h17⟩
  rw [trace780, pc]
  simp [plan780, BitVec.add_assoc]

theorem selected788 (run : Executed linked u .at788 (Block.at788.out linked u))
    (pc : u.pc = linkedAddress linked + 788#64) :
    Selected linked u (plan788 linked) (Block.at788.out linked u) := by
  refine ⟨run.follows rfl ?_, run.loaded, (values788 linked u).2.1,
    fun r _ _ _ h17 => kept788 linked u r h17⟩
  rw [trace788, pc]
  simp [plan788, BitVec.add_assoc]

end Discv5.ENRDecode.RISCV64
