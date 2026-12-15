import ImportedProofs.Discv5ENRDecode.RISCV64.NameTests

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

theorem FieldAt.name498 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 498#64) (width : key.length = 2)
    (packed : u.reg 5#5 = name2 input.bytes key) :
    let v := Block.at498.out linked u
    Selected linked u (plan498 linked) v ∧
    v.pc = if wireRowBytes input.bytes key = KEY_IP
      then linkedAddress linked + 506#64 else linkedAddress linked + 814#64 := by
  obtain ⟨h, g⟩ := f.constants.half 4 (by decide) (by decide)
  have run := ready498 f.image pc (by rw [f.keys]; exact h) (by rw [f.keys]; exact g)
  refine ⟨selected498 run pc f.keys, (values498 linked u).1.trans ?_⟩
  rw [packed, f.keys]
  simp only [f.constants.match4 f.keyFit width, ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

def choose2 (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record) : Plan :=
  let p := plan444 linked (payloadStart s input key)
  if wireRowBytes input.bytes key = KEY_ID then p else p +++ plan498 linked

def dest2 (linked : LinkedImage) (name : ByteArray) :=
  if name = KEY_ID then linkedAddress linked + 466#64
  else if name = KEY_IP then linkedAddress linked + 506#64 else linkedAddress linked + 814#64

theorem FieldAt.choose2_path (f : FieldAt linked s u input key value) (width : key.length = 2)
    (pc : u.pc = linkedAddress linked + 444#64) :
    ∃ v, Selected linked u (choose2 linked s input key) v ∧ v.pc = dest2 linked (wireRowBytes input.bytes key) := by
  obtain ⟨first, packed, next⟩ := f.name444 pc width
  by_cases test : wireRowBytes input.bytes key = KEY_ID
  · simp only [choose2, dest2, if_pos test]
    exact ⟨_, first, next.trans (if_pos test)⟩
  obtain ⟨last, target⟩ := (f.keep first).name498 (next.trans (if_neg test)) width packed
  simp only [choose2, dest2, if_neg test]
  exact ⟨_, first.join last, target⟩

theorem FieldAt.name620 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 620#64) (width : key.length = 3)
    (packed : u.reg 5#5 = name3 input.bytes key) :
    let v := Block.at620.out linked u
    Selected linked u (plan620 linked) v ∧
    v.pc = if wireRowBytes input.bytes key = KEY_IP6
      then linkedAddress linked + 628#64 else linkedAddress linked + 814#64 := by
  have g := f.constants.word 12 (by decide) (by decide)
  have run := ready620 f.image pc (by rw [f.keys]; exact g)
  refine ⟨selected620 run pc f.keys, (values620 linked u).1.trans ?_⟩
  rw [packed, f.keys]
  simp only [f.constants.match12 f.keyFit width, ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

def choose3 (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record) : Plan :=
  let p := plan544 linked (payloadStart s input key)
  if wireRowBytes input.bytes key = KEY_UDP then p else p +++ plan620 linked

def dest3 (linked : LinkedImage) (name : ByteArray) :=
  if name = KEY_UDP then linkedAddress linked + 576#64
  else if name = KEY_IP6 then linkedAddress linked + 628#64 else linkedAddress linked + 814#64

theorem FieldAt.choose3_path (f : FieldAt linked s u input key value) (width : key.length = 3)
    (pc : u.pc = linkedAddress linked + 544#64) :
    ∃ v, Selected linked u (choose3 linked s input key) v ∧ v.pc = dest3 linked (wireRowBytes input.bytes key) := by
  obtain ⟨first, packed, next⟩ := f.name544 pc width
  by_cases test : wireRowBytes input.bytes key = KEY_UDP
  · simp only [choose3, dest3, if_pos test]
    exact ⟨_, first, next.trans (if_pos test)⟩
  obtain ⟨last, target⟩ := (f.keep first).name620 (next.trans (if_neg test)) width packed
  simp only [choose3, dest3, if_neg test]
  exact ⟨_, first.join last, target⟩

end Discv5.ENRDecode.RISCV64
