import ImportedProofs.Discv5ENRDecode.RISCV64.LiteralMatch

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

structure Selected (linked : LinkedImage) (u : CPU) (plan : Plan) (v : CPU) : Prop where
  path : Follows linked u plan v
  image : Resident linked v
  mem : v.mem = u.mem
  kept : ∀ r, r ≠ 5#5 → r ≠ 13#5 → r ≠ 14#5 → r ≠ 17#5 → v.reg r = u.reg r

theorem Selected.join (x : Selected linked u p v) (y : Selected linked v q t) :
    Selected linked u (p +++ q) t :=
  ⟨x.path.thenPath y.path, y.image, y.mem.trans x.mem,
    fun r a b c d => (y.kept r a b c d).trans (x.kept r a b c d)⟩

theorem Selected.pair (x : Selected linked u p v) : PairKept u v := by
  intro r h
  refine x.kept r ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

structure FieldAt (linked : LinkedImage) (s u : CPU) (input : ByteList) (key value : Record) : Prop where
  image : Resident linked u
  constants : Literals linked u
  wire : Wire s u input
  keyArgs : KeyArguments s u input key
  ptr : u.reg 6#5 = payloadStart s input value
  len : u.reg 7#5 = BitVec.ofNat 64 value.length
  keys : u.reg 15#5 = keysBase linked
  keyFit : key.offset + key.length ≤ input.bytes.size
  valFit : value.offset + value.length ≤ input.bytes.size
  small : input.bytes.size ≤ 300

theorem FieldAt.keep (f : FieldAt linked s u input key value) (path : Selected linked u p v) :
    FieldAt linked s v input key value :=
  ⟨path.image, f.constants.keep path.mem, f.wire.keep path.mem, path.pair.args f.keyArgs,
    (path.kept 6 (by decide) (by decide) (by decide) (by decide)).trans f.ptr,
    (path.kept 7 (by decide) (by decide) (by decide) (by decide)).trans f.len,
    (path.kept 15 (by decide) (by decide) (by decide) (by decide)).trans f.keys,
    f.keyFit, f.valFit, f.small⟩

def plan444 (linked : LinkedImage) (a : Addr) : Plan :=
  ⟨6, (fetchGranules (linkedAddress linked + 444#64) 4 ++ [Access.read a .byte]) ++
      (fetchGranules (linkedAddress linked + 448#64) 4 ++ [Access.read (a + 1#64) .byte]) ++
      fetchGranules (linkedAddress linked + 452#64) 2 ++
      fetchGranules (linkedAddress linked + 454#64) 4 ++
      (fetchGranules (linkedAddress linked + 458#64) 4 ++ [Access.read (keysBase linked) .byte, Access.read ((keysBase linked) + 1#64) .byte]) ++
      fetchGranules (linkedAddress linked + 462#64) 4⟩

def plan466 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 466#64) 2 ++
      fetchGranules (linkedAddress linked + 468#64) 4⟩

def plan472 (linked : LinkedImage) (a : Addr) : Plan :=
  ⟨6, (fetchGranules (linkedAddress linked + 472#64) 4 ++ [Access.read a .byte]) ++
      (fetchGranules (linkedAddress linked + 476#64) 4 ++ [Access.read (a + 1#64) .byte]) ++
      fetchGranules (linkedAddress linked + 480#64) 2 ++
      fetchGranules (linkedAddress linked + 482#64) 2 ++
      (fetchGranules (linkedAddress linked + 484#64) 4 ++ [Access.read ((keysBase linked) + 2#64) .byte, Access.read (((keysBase linked) + 2#64) + 1#64) .byte]) ++
      fetchGranules (linkedAddress linked + 488#64) 4⟩

def plan498 (linked : LinkedImage) : Plan :=
  ⟨2, (fetchGranules (linkedAddress linked + 498#64) 4 ++ [Access.read ((keysBase linked) + 4#64) .byte, Access.read (((keysBase linked) + 4#64) + 1#64) .byte]) ++
      fetchGranules (linkedAddress linked + 502#64) 4⟩

def plan506 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 506#64) 2 ++
      fetchGranules (linkedAddress linked + 508#64) 4⟩

def plan538 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 538#64) 2 ++
      fetchGranules (linkedAddress linked + 540#64) 4⟩

def plan544 (linked : LinkedImage) (a : Addr) : Plan :=
  ⟨9, (fetchGranules (linkedAddress linked + 544#64) 4 ++ [Access.read a .byte]) ++
      (fetchGranules (linkedAddress linked + 548#64) 4 ++ [Access.read (a + 1#64) .byte]) ++
      fetchGranules (linkedAddress linked + 552#64) 2 ++
      fetchGranules (linkedAddress linked + 554#64) 4 ++
      (fetchGranules (linkedAddress linked + 558#64) 4 ++ [Access.read (a + 2#64) .byte]) ++
      fetchGranules (linkedAddress linked + 562#64) 2 ++
      fetchGranules (linkedAddress linked + 564#64) 4 ++
      (fetchGranules (linkedAddress linked + 568#64) 4 ++ [Access.read ((keysBase linked) + 8#64) .word]) ++
      fetchGranules (linkedAddress linked + 572#64) 4⟩

def plan576 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 576#64) 2 ++
      fetchGranules (linkedAddress linked + 578#64) 4⟩

def plan582 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 582#64) 4⟩

def plan586 (linked : LinkedImage) (a : Addr) : Plan :=
  ⟨2, (fetchGranules (linkedAddress linked + 586#64) 4 ++ [Access.read a .byte]) ++
      fetchGranules (linkedAddress linked + 590#64) 4⟩

def plan620 (linked : LinkedImage) : Plan :=
  ⟨2, (fetchGranules (linkedAddress linked + 620#64) 4 ++ [Access.read ((keysBase linked) + 12#64) .word]) ++
      fetchGranules (linkedAddress linked + 624#64) 4⟩

def plan628 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 628#64) 2 ++
      fetchGranules (linkedAddress linked + 630#64) 4⟩

def plan660 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 660#64) 2 ++
      fetchGranules (linkedAddress linked + 662#64) 4⟩

def plan666 (linked : LinkedImage) (a : Addr) : Plan :=
  ⟨12, (fetchGranules (linkedAddress linked + 666#64) 4 ++ [Access.read a .byte]) ++
      (fetchGranules (linkedAddress linked + 670#64) 4 ++ [Access.read (a + 1#64) .byte]) ++
      fetchGranules (linkedAddress linked + 674#64) 2 ++
      fetchGranules (linkedAddress linked + 676#64) 4 ++
      (fetchGranules (linkedAddress linked + 680#64) 4 ++ [Access.read (a + 2#64) .byte]) ++
      fetchGranules (linkedAddress linked + 684#64) 2 ++
      fetchGranules (linkedAddress linked + 686#64) 4 ++
      (fetchGranules (linkedAddress linked + 690#64) 4 ++ [Access.read (a + 3#64) .byte]) ++
      fetchGranules (linkedAddress linked + 694#64) 2 ++
      fetchGranules (linkedAddress linked + 696#64) 4 ++
      (fetchGranules (linkedAddress linked + 700#64) 4 ++ [Access.read ((keysBase linked) + 16#64) .word]) ++
      fetchGranules (linkedAddress linked + 704#64) 4⟩

def plan708 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 708#64) 2 ++
      fetchGranules (linkedAddress linked + 710#64) 4⟩

def plan714 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 714#64) 4⟩

def plan718 (linked : LinkedImage) (a : Addr) : Plan :=
  ⟨2, (fetchGranules (linkedAddress linked + 718#64) 4 ++ [Access.read a .byte]) ++
      fetchGranules (linkedAddress linked + 722#64) 4⟩

def plan752 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 752#64) 2 ++
      fetchGranules (linkedAddress linked + 754#64) 4⟩

def plan758 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 758#64) 2⟩

def plan760 (linked : LinkedImage) (a : Addr) (i : Nat) : Plan :=
  ⟨5, fetchGranules (linkedAddress linked + 760#64) 4 ++
      (fetchGranules (linkedAddress linked + 764#64) 4 ++ [Access.read (a + BitVec.ofNat 64 i) .byte]) ++
      fetchGranules (linkedAddress linked + 768#64) 4 ++
      (fetchGranules (linkedAddress linked + 772#64) 4 ++ [Access.read (((keysBase linked) + BitVec.ofNat 64 i) + 24#64) .byte]) ++
      fetchGranules (linkedAddress linked + 776#64) 4⟩

def plan780 (linked : LinkedImage) : Plan :=
  ⟨3, fetchGranules (linkedAddress linked + 780#64) 2 ++
      fetchGranules (linkedAddress linked + 782#64) 2 ++
      fetchGranules (linkedAddress linked + 784#64) 4⟩

def plan788 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 788#64) 4 ++
      fetchGranules (linkedAddress linked + 792#64) 4⟩

end Discv5.ENRDecode.RISCV64
