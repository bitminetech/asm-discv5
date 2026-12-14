import ImportedProofs.Discv5ENRDecode.RISCV64.KeyOrder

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

def priorKey (s u : CPU) (input : ByteList) : Option Record → Prop
  | none => u.reg 24#5 = 0#64
  | some row => Previous s u input row

def orderedKey (wire : ByteArray) (key : Record) : Option Record → Prop
  | none => True
  | some p => keyLt (wireRowBytes wire p) (wireRowBytes wire key)

def allowedKey (wire : ByteArray) (key : Record) (prior : Option Record) : Prop :=
  key.kind = .bytes ∧ orderedKey wire key prior

def gatePlan (linked : LinkedImage) (s : CPU) (input : ByteList) (i : Nat) (key : Record)
    (prior : Option Record) : Plan :=
  let first := plan238 linked s i
  let both := first +++ plan254 linked s i
  if key.kind = .bytes then
    match prior with
    | none => both
    | some p => both +++ keyOrderPlan linked s input p key
  else first

def GateResult (linked : LinkedImage) (s u : CPU) (input : ByteList) (key : Record) (prior : Option Record) :=
  (allowedKey input.bytes key prior ∧ u.pc = linkedAddress linked + 314#64 ∧
    KeyArguments s u input key ∧ key.offset + key.length ≤ input.bytes.size) ∨
  (¬allowedKey input.bytes key prior ∧ u.pc = linkedAddress linked + 1004#64)

theorem Reading.key_gate (r : Reading linked s input rows u) (reads : LocalReads s u)
    (pc : u.pc = linkedAddress linked + 238#64) (w : Wire s u input)
    (wf : WellFormed rows input.bytes) (len : input.bytes.size ≤ 300)
    (i : Nat) (idx : u.reg 23#5 = BitVec.ofNat 64 i) (hi : i < rows.size)
    (prior : Option Record) (before : priorKey s u input prior) :
    let k := recordAt rows i
    ∃ v, Follows linked u (gatePlan linked s input i k prior) v ∧ Reading linked s input rows v ∧
      ScanKept u v ∧ GateResult linked s v input k prior := by
  obtain ⟨first, here, mem, row, branch⟩ := r.key_kind pc idx hi
  have f : ScanKept u (Block.at238.out linked u) :=
    ⟨mem, kept238 linked u 23 (by decide) (by decide) (by decide),
      kept238 linked u 24 (by decide) (by decide) (by decide),
      kept238 linked u 25 (by decide) (by decide) (by decide),
      kept238 linked u 26 (by decide) (by decide) (by decide)⟩
  by_cases kind : (recordAt rows i).kind = .bytes
  case neg =>
    simp only [gatePlan, if_neg kind]
    exact ⟨_, first, here, f, .inr ⟨fun h => kind h.1, branch.trans (if_neg kind)⟩⟩
  rw [if_pos kind] at branch
  have fields := (wf.record i hi).2.2
  rw [kind] at fields
  have fit : (recordAt rows i).offset + (recordAt rows i).length ≤ input.bytes.size := fields.2
  obtain ⟨second, there, mem', ptr, width, next⟩ := here.key_slice branch hi row
  have g : ScanKept _ (Block.at254.out linked (Block.at238.out linked u)) :=
    ⟨mem', kept254 linked _ 23 (by decide) (by decide),
      kept254 linked _ 24 (by decide) (by decide),
      kept254 linked _ 25 (by decide) (by decide),
      kept254 linked _ 26 (by decide) (by decide)⟩
  have head := first.thenPath second
  have kept := f.trans g
  have args : KeyArguments s (Block.at254.out linked (Block.at238.out linked u)) input (recordAt rows i) :=
    ⟨ptr, width⟩
  rw [f.previous] at next
  cases prior with
  | none =>
    simp only [gatePlan, if_pos kind]
    exact ⟨_, head, there, kept, .inl ⟨⟨kind, trivial⟩, next.trans (if_pos before), args, fit⟩⟩
  | some prev =>
    change Previous s u input prev at before
    rw [if_neg (fun h => before.live (before.ptr.symm.trans h))] at next
    obtain ⟨v, path, last, stable, values, finish⟩ := there.order (reads.same kept.mem) next
      (w.keep kept.mem) (before.keep kept) args fit len
    simp only [gatePlan, if_pos kind]
    refine ⟨v, head.thenPath path, last, kept.trans stable, ?_⟩
    split at finish
    next yes => exact .inl ⟨⟨kind, yes⟩, finish, values, fit⟩
    next no => exact .inr ⟨fun h => no h.2, finish⟩

end Discv5.ENRDecode.RISCV64
