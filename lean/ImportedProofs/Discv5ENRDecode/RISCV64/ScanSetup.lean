import ImportedProofs.Discv5ENRDecode.RISCV64.ScanPrepare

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


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

variable {prev : Option Record} {flags : Addr}

open scoped Classical

noncomputable def setupPlan (linked : LinkedImage) (s : CPU) (input : ByteList)
    (rows : Array Record) (i n : Nat) (prev : Option Record) :=
  let first := checkPlan linked s input rows i prev
  if allowedKey input.bytes (recordAt rows i) prev then first +++ preparePlan linked s n else first

def AcceptsPair (input : ByteList) (rows : Array Record) (i n : Nat) (prev : Option Record) :=
  allowedKey input.bytes (recordAt rows i) prev ∧ n < 128 ∧ i+1 < rows.size

theorem LoopAt.setup_cost (c : LoopAt linked s u input rows i n flags prev)
    (small : input.bytes.size ≤ 300) :
    (setupPlan linked s input rows i n prev).steps ≤ 3329 := by
  have cost := c.check_cost small
  have prepare : (preparePlan linked s n).steps ≤ 6 := by
    unfold preparePlan
    split <;> simp only [Plan.join, plan314, plan326] <;> decide
  unfold setupPlan
  split
  · exact Nat.add_le_add cost prepare
  · exact cost.trans (by decide)

theorem LoopAt.setup (c : LoopAt linked s u input rows i n flags prev)
    (state : ScanState linked s input rows u)
    (env : ScanHost layout ram linked start s input size placement) (perm : SamePermission s u)
    (wf : WellFormed rows input.bytes) (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (small : input.bytes.size ≤ 300) (hi : i < rows.size) :
    ∃ v, Follows linked u (setupPlan linked s input rows i n prev) v ∧ ScanState linked s input rows v ∧
      ((¬AcceptsPair input rows i n prev ∧ v.pc = linkedAddress linked + 1004#64) ∨
       (AcceptsPair input rows i n prev ∧ v.mem = savedLength s u.mem (recordAt rows i) ∧
         ReadyPair linked s v input rows i n flags (recordAt rows i))) := by
  obtain ⟨v, first, next, kept, checked⟩ := c.check state wf small hi
  unfold setupPlan
  rcases checked with ⟨yes, pc, args, fit⟩ | ⟨no, pc⟩
  · simp only [if_pos yes]
    have perm' : SamePermission s v := fun a => (perm a).trans (first.permissions a)
    obtain ⟨t, last, final, mem, result⟩ := next.prepare env.buffers env.enough perm' parsed pc
      (kept.index.trans c.index) (kept.pairs.trans c.count) (kept.fields.trans c.mask)
      hi c.room args fit
    refine ⟨_, first.thenPath last, final, ?_⟩
    rcases result with ⟨bad, reject⟩ | ready
    · exact .inl ⟨fun h => bad h.2, reject⟩
    · rw [kept.mem] at mem
      exact .inr ⟨⟨yes, ready.room, ready.present⟩, mem, ready⟩
  · simp only [if_neg no]
    exact ⟨_, first, next, .inl ⟨fun h => no h.1, pc⟩⟩

end Discv5.ENRDecode.RISCV64
