import ImportedProofs.Discv5ENRDecode.RISCV64.KeyData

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

structure ScanKept (u v : CPU) : Prop where
  mem : v.mem = u.mem
  index : v.reg 23#5 = u.reg 23#5
  previous : v.reg 24#5 = u.reg 24#5
  pairs : v.reg 25#5 = u.reg 25#5
  fields : v.reg 26#5 = u.reg 26#5

theorem ScanKept.trans {t : CPU} (h : ScanKept u v) (g : ScanKept v t) : ScanKept u t :=
  ⟨g.mem.trans h.mem, g.index.trans h.index, g.previous.trans h.previous, g.pairs.trans h.pairs,
    g.fields.trans h.fields⟩

theorem Previous.keep (p : Previous s u input prev) (k : ScanKept u v) : Previous s v input prev :=
  ⟨k.previous.trans p.ptr, p.live, by rw [k.mem]; exact p.width, p.fit⟩

def keyOrderPlan (linked : LinkedImage) (s : CPU) (input : ByteList) (prev key : Record) : Plan :=
  plan268 linked s +++ orderPlan linked (payloadStart s input prev) (payloadStart s input key)
    (rowBytes input.bytes prev) (rowBytes input.bytes key) 0

theorem Reading.order (r : Reading linked s input rows u)
    (reads : LocalReads s u) (pc : u.pc = linkedAddress linked + 268#64)
    (w : Wire s u input) (prior : Previous s u input prev) (args : KeyArguments s u input key)
    (fit : key.offset + key.length ≤ input.bytes.size) (len : input.bytes.size ≤ 300) :
    ∃ v, Follows linked u (keyOrderPlan linked s input prev key) v ∧
      Reading linked s input rows v ∧ ScanKept u v ∧ KeyArguments s v input key ∧
      v.pc = if keyLt (wireRowBytes input.bytes prev) (wireRowBytes input.bytes key)
        then linkedAddress linked + 314#64 else linkedAddress linked + 1004#64 := by
  obtain ⟨first, here, next, z, o⟩ := r.order_start reads pc w prior args fit len
  obtain ⟨v, path, result⟩ := o.loop here.image next 0 (Nat.zero_le _) z
  have cur : Cursor s v input rows := by
    apply here.cursor.keep
    intro k hk
    refine path.kept k ?_ ?_ ?_
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have kept (k : Reg) (h : k ∈ ([23,24,25,26,30,31] : List Reg)) : v.reg k = u.reg k := by
    refine (path.kept k ?_ ?_ ?_).trans (kept268 linked u k ?_ ?_)
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨_, first.thenPath path.path, here.same cur path.mem,
    ⟨path.mem.trans (values268 linked u).2.1, kept 23 (by decide), kept 24 (by decide),
      kept 25 (by decide), kept 26 (by decide)⟩,
    ⟨(kept 30 (by decide)).trans args.ptr, (kept 31 (by decide)).trans args.width⟩, ?_⟩
  simpa only [List.drop_zero, row_bytes prior.fit, row_bytes fit, keyLt] using result

theorem key_order_bound (linked : LinkedImage) (s : CPU) (input : ByteList)
    (bound : prev.offset + prev.length ≤ input.bytes.size) (len : input.bytes.size ≤ 300) (key : Record) :
    (keyOrderPlan linked s input prev key).steps ≤ 3313 := by
  have h := order_bound linked (payloadStart s input prev) (payloadStart s input key)
    (rowBytes input.bytes prev) (rowBytes input.bytes key) 0
  simp only [rowBytes, List.length_map, List.length_range] at h
  simp only [keyOrderPlan, Plan.join, plan268, rowBytes]
  omega

end Discv5.ENRDecode.RISCV64
