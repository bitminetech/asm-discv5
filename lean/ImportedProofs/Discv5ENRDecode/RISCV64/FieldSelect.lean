import ImportedProofs.Discv5ENRDecode.RISCV64.ShortNames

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

def fieldTarget (linked : LinkedImage) (name : ByteArray) :=
  if name = KEY_ID then linkedAddress linked + 466#64 else
  if name = KEY_IP then linkedAddress linked + 506#64 else
  if name = KEY_UDP then linkedAddress linked + 576#64 else
  if name = KEY_IP6 then linkedAddress linked + 628#64 else
  if name = KEY_UDP6 then linkedAddress linked + 708#64 else nineDest linked name

def dest4 (linked : LinkedImage) (name : ByteArray) :=
  if name = KEY_UDP6 then linkedAddress linked + 708#64 else linkedAddress linked + 814#64

theorem field_length (linked : LinkedImage) (name : ByteArray) {n : Nat} (len : name.size = n) :
    fieldTarget linked name = if n = 2 then dest2 linked name else if n = 3 then dest3 linked name
      else if n = 4 then dest4 linked name else nineDest linked name := by
  subst n
  by_cases k0 : name = KEY_ID
  · subst name; cases linked <;> decide +kernel
  by_cases k1 : name = KEY_IP
  · subst name; cases linked <;> decide +kernel
  by_cases k2 : name = KEY_UDP
  · subst name; cases linked <;> decide +kernel
  by_cases k3 : name = KEY_IP6
  · subst name; cases linked <;> decide +kernel
  by_cases k4 : name = KEY_UDP6
  · subst name; cases linked <;> decide +kernel
  by_cases k5 : name = keySecp256k1
  · subst name; cases linked <;> decide +kernel
  simp [fieldTarget, dest2, dest3, dest4, nineDest, k0, k1, k2, k3, k4, k5]

def from4 (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record) :=
  Plan.join (plan660 linked)
    (if key.length = 4 then plan666 linked (payloadStart s input key) else ninePlan linked s input key)

def from3 (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record) :=
  Plan.join (plan538 linked)
    (if key.length = 3 then choose3 linked s input key else from4 linked s input key)

def selectPlan (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record) :=
  if key.length = 2 then choose2 linked s input key else from3 linked s input key

theorem FieldAt.select (f : FieldAt linked s u input key value) (pc : u.pc = dispatchPC linked key) :
    ∃ v, Selected linked u (selectPlan linked s input key) v ∧
      v.pc = fieldTarget linked (wireRowBytes input.bytes key) := by
  rw [field_length linked _ (row_size f.keyFit)]
  unfold dispatchPC at pc
  by_cases two : key.length = 2
  · simp only [selectPlan, if_pos two]
    exact f.choose2_path two (pc.trans (if_pos two))
  obtain ⟨first, next⟩ := f.test538 (pc.trans (if_neg two))
  simp only [selectPlan, if_neg two, from3]
  by_cases three : key.length = 3
  · obtain ⟨_, tail, endPC⟩ := (f.keep first).choose3_path three (next.trans (if_pos three))
    simp only [if_pos three]
    exact ⟨_, first.join tail, endPC⟩
  obtain ⟨second, branch⟩ := (f.keep first).test660 (next.trans (if_neg three))
  have mid := f.keep (first.join second)
  simp only [if_neg three, from4]
  by_cases four : key.length = 4
  · obtain ⟨last, _, endPC⟩ := mid.name666 (branch.trans (if_pos four)) four
    simp only [if_pos four]
    exact ⟨_, first.join (second.join last), endPC⟩
  · obtain ⟨_, last, endPC⟩ := mid.select9 (branch.trans (if_neg four))
    simp only [if_neg four]
    exact ⟨_, first.join (second.join last), endPC⟩

theorem selection_bound (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record) :
    (selectPlan linked s input key).steps ≤ 79 := by
  have long := secp_bound linked s input key 0 (by decide)
  unfold selectPlan from3 from4 choose2 choose3 ninePlan
  split_ifs <;> simp only [Plan.join, plan444, plan498, plan538, plan544, plan620, plan660, plan666,
    plan752, plan758] <;> omega

end Discv5.ENRDecode.RISCV64
