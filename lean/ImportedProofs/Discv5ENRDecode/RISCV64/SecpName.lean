import ImportedProofs.Discv5ENRDecode.RISCV64.SecpOctet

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

def suffixMatch (wire : ByteArray) (key : Record) (i : Nat) :=
  ∀ j, i ≤ j → j < 9 → wire.data[key.offset + j]! = keySecp256k1.data[j]!

theorem full_match (fit : key.offset + key.length ≤ wire.size) (width : key.length = 9) :
    suffixMatch wire key 0 ↔ wireRowBytes wire key = keySecp256k1 := by
  have len : (rowBytes wire key).length = 9 := by simp [rowBytes, width]
  have data : wireRowBytes wire key = keySecp256k1 ↔
      rowBytes wire key = keySecp256k1.data.toList := by
    rw [row_bytes fit]
    exact ⟨fun eq => by rw [eq], fun eq => ByteArray.ext (Array.toList_inj.mp eq)⟩
  rw [data]
  constructor
  · intro same
    apply List.ext_getElem
    · exact len
    · intro j hj hk
      have bound : j < keySecp256k1.data.size := by simpa only [Array.length_toList] using hk
      simp only [rowBytes, List.getElem_map, List.getElem_range, Array.getElem_toList]
      rw [same j (Nat.zero_le _) bound, getElem!_pos keySecp256k1.data j bound]
  · intro eq j _ hj
    have left : j < (rowBytes wire key).length := len.symm ▸ hj
    have right : j < keySecp256k1.data.size := hj
    have h := congrArg (fun xs : List UInt8 => xs[j]!) eq
    dsimp only at h
    rw [getElem!_pos (rowBytes wire key) j left, getElem!_pos keySecp256k1.data.toList j (show j < keySecp256k1.data.toList.length from hj)] at h
    rw [getElem!_pos keySecp256k1.data j right]
    simpa only [rowBytes, List.getElem_map, List.getElem_range, Array.getElem_toList] using h

def secpPlan (linked : LinkedImage) (s : CPU) (input : ByteList) (key : Record) (i : Nat) : Plan :=
  let test := plan760 linked (payloadStart s input key) i
  let advance := test +++ plan780 linked
  if input.bytes.data[key.offset + i]! = keySecp256k1.data[i]! then
    if i + 1 < 9 then advance +++ secpPlan linked s input key (i + 1) else advance
  else test
termination_by 9 - i

open scoped Classical in
theorem FieldAt.secp_loop {u : CPU} (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 760#64) (width : key.length = 9)
    (i : Nat) (idx : u.reg 5#5 = BitVec.ofNat 64 i) (fit : i < 9) :
    ∃ v, Selected linked u (secpPlan linked s input key i) v ∧
      v.pc = if suffixMatch input.bytes key i then linkedAddress linked + 788#64
        else linkedAddress linked + 814#64 := by
  obtain ⟨test, index, next⟩ := f.secp_octet pc width idx fit
  rw [secpPlan]
  by_cases eq : input.bytes.data[key.offset + i]! = keySecp256k1.data[i]!
  case neg =>
    have no : ¬suffixMatch input.bytes key i := fun h => eq (h i le_rfl fit)
    simp only [if_neg no, if_neg eq]
    exact ⟨_, test, next.trans (if_neg eq)⟩
  obtain ⟨advance, count, branch⟩ := (f.keep test).secp_next (next.trans (if_pos eq)) index fit
  have both := test.join advance
  simp only [if_pos eq]
  by_cases more : i + 1 < 9
  · have iff : suffixMatch input.bytes key i ↔ suffixMatch input.bytes key (i + 1) := by
      constructor
      · exact fun h j h1 h2 => h j (by omega) h2
      · intro h j h1 h2
        by_cases same : j = i
        · subst j; exact eq
        · exact h j (by omega) h2
    obtain ⟨v, tail, endPC⟩ := (f.keep both).secp_loop (branch.trans (if_pos more)) width (i + 1) count more
    simp only [if_pos more, iff]
    exact ⟨_, both.join tail, endPC⟩
  · have done : suffixMatch input.bytes key i := by
      intro j h1 h2
      rw [show j = i by omega]; exact eq
    simp only [if_neg more, if_pos done]
    exact ⟨_, both, branch.trans (if_neg more)⟩
termination_by 9 - i

end Discv5.ENRDecode.RISCV64
