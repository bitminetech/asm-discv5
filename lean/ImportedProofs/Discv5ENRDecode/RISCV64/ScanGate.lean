import ImportedProofs.Discv5ENRDecode.RISCV64.ScanState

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

def checkPlan (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record)
    (i : Nat) (prev : Option Record) :=
  plan234 linked +++ gatePlan linked s input i (recordAt rows i) prev

theorem LoopAt.check_cost (c : LoopAt linked s u input rows i n flags prev)
    (small : input.bytes.size ≤ 300) :
    (checkPlan linked s input rows i prev).steps ≤ 3323 := by
  unfold checkPlan gatePlan
  cases prev with
  | none => split <;> simp only [Plan.join, plan234, plan238, plan254] <;> decide
  | some last =>
    have fit := (show Previous s u input last from c.previous).fit
    have lim := order_bound linked (payloadStart s input last) (payloadStart s input (recordAt rows i))
      (rowBytes input.bytes last) (rowBytes input.bytes (recordAt rows i)) 0
    have len : (rowBytes input.bytes last).length = last.length := by simp [rowBytes]
    rw [len] at lim
    split <;> simp only [Plan.join, plan234, plan238, plan254, keyOrderPlan, plan268] <;> omega

theorem LoopAt.check (c : LoopAt linked s u input rows i n flags prev)
    (state : ScanState linked s input rows u) (wf : WellFormed rows input.bytes)
    (small : input.bytes.size ≤ 300) (hi : i < rows.size) :
    ∃ v, Follows linked u (checkPlan linked s input rows i prev) v ∧
      ScanState linked s input rows v ∧ ScanKept u v ∧ GateResult linked s v input (recordAt rows i) prev := by
  obtain ⟨first, next, mem, idx, pc⟩ := state.reading.scan_test c.pc c.index
    (hi.trans state.reading.data.total_fits)
  rw [if_pos hi] at pc
  have k : ScanKept u (Block.at234.out linked u) :=
    ⟨mem, kept234 linked u 23, kept234 linked u 24, kept234 linked u 25, kept234 linked u 26⟩
  obtain ⟨v, last, reading, kept, result⟩ := next.key_gate (state.locals.same mem) pc (state.wire.keep mem)
    wf small i idx hi prev (priorKey.keep c.previous k)
  exact ⟨_, first.thenPath last, state.same reading (kept.mem.trans mem), k.trans kept, result⟩

def finishPlan (linked : LinkedImage) := plan234 linked +++ plan836 linked

theorem LoopAt.finish (c : LoopAt linked s u input rows i n flags prev)
    (state : ScanState linked s input rows u) (done : rows.size ≤ i) :
    ∃ v, Follows linked u (finishPlan linked) v ∧ ScanState linked s input rows v ∧
      v.mem = u.mem ∧ v.reg 25#5 = BitVec.ofNat 64 n ∧
      v.pc = if flags = 3#64 then linkedAddress linked + 842#64 else linkedAddress linked + 1004#64 := by
  obtain ⟨first, next, mem, _, pc⟩ := state.reading.scan_test c.pc c.index
    (c.bound.trans_lt state.reading.data.total_fits)
  rw [if_neg (Nat.not_lt_of_ge done)] at pc
  obtain ⟨last, final, same, dst⟩ := next.required pc
  rw [kept234, c.mask] at dst
  exact ⟨_, first.thenPath last, state.same final (same.trans mem), same.trans mem,
    (kept836 linked _ 25 (by decide)).trans ((kept234 linked u 25).trans c.count), dst⟩

end Discv5.ENRDecode.RISCV64
