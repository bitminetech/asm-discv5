import ImportedProofs.Discv5ENRDecode.RISCV64.Iteration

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

def iterationScript (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) (i n : Nat) :=
  let first := publication linked s input rows i n
  if pairAction input rows i = .reject then first else first ++ [.parent (plan814 linked s i)]

theorem iteration_bound (linked : LinkedImage) (s : CPU) (input : ByteList)
    (rows : Array Record) (i n : Nat) : ticks (iterationScript linked s input rows i n) ≤ 380 := by
  have cost := publication_bound linked s input rows i n
  unfold iterationScript
  split
  · exact cost.trans (by decide)
  · rw [ticks_append, single_parent]
    exact Nat.add_le_add cost (show (plan814 linked s i).steps ≤ 7 from Nat.le_refl _)

structure Iteration (s : CPU) (input : ByteList) (rows : Array Record) (i n : Nat) (x y : Memory) : Prop where
  wire : ∀ j, j < input.bytes.size → (publishMem s x rows i n).read8 (wireAddr s input j) =
    input.bytes.data[j]!.toBitVec
  mem : y = actionMemory s input (recordAt rows (i+1)) (publishMem s x rows i n) (pairAction input rows i)

theorem ReadyPair.iterate (ready : ReadyPair linked s u input rows i n flags (recordAt rows i))
    (state : ScanState linked s input rows u)
    (env : ScanHost layout ram linked start s input size placement) (here : Live layout ram start s m u)
    (wf : WellFormed rows input.bytes) (small : input.bytes.size ≤ 300)
    (time : peers.length = ticks (iterationScript linked s input rows i n)) :
    ∃ final v, ScanPath layout ram linked start s m peers (iterationScript linked s input rows i n) final v ∧
      ScanState linked s input rows v ∧
      ((pairAction input rows i = .reject ∧ v.pc = linkedAddress linked + 1004#64) ∨
       (pairAction input rows i ≠ .reject ∧ LoopAt linked s v input rows (nextIndex rows i) (n+1)
         (actionMask flags (pairAction input rows i)) (some (recordAt rows i)) ∧
         Iteration s input rows i n u.mem v.mem)) := by
  by_cases reject : pairAction input rows i = .reject
  · simp only [iterationScript, if_pos reject] at time ⊢
    obtain ⟨final, v, path, next, result⟩ := ready.publish state env here wf small time
    exact ⟨_, _, path, next, .inl ⟨reject, result.pc.trans (if_pos reject)⟩⟩
  simp only [iterationScript, if_neg reject] at time ⊢
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers _ _ time
  obtain ⟨middle, v, first, next, result⟩ := ready.publish state env here wf small hl
  obtain ⟨run, final, same, pc, idx, count, prev, mask⟩ := next.reading.advance
    (result.pc.trans (if_neg reject)) ready.present result.index result.count
  rw [single_parent] at hr
  obtain ⟨out, last⟩ := run.scan env.platform first.live hr
  have prior : Previous s (Block.at814.out linked v) input (recordAt rows i) :=
    ⟨prev.trans result.prior.ptr, result.prior.live, by rw [same]; exact result.prior.width,
      result.prior.fit⟩
  have bound : nextIndex rows i ≤ rows.size := (wf.record _ ready.present).2.1
  exact ⟨_, _, first.append last, next.same final same, .inr ⟨reject,
    ⟨pc, idx, count, mask.trans result.mask, prior, bound, ready.room⟩,
    ⟨result.wire, same.trans result.mem⟩⟩⟩

end Discv5.ENRDecode.RISCV64
