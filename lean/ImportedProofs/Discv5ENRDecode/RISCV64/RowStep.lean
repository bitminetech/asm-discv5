import ImportedProofs.Discv5ENRDecode.RISCV64.Iterate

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

structure Admits (input : ByteList) (rows : Array Record) (prev : Option Record) (i n : Nat) : Prop where
  valid : allowedKey input.bytes (recordAt rows i) prev
  room : n < 128
  present : i + 1 < rows.size
  accepted : pairAction input rows i ≠ .reject

noncomputable def stepScript (linked : LinkedImage) (s : CPU) (input : ByteList)
    (rows : Array Record) (i n : Nat) (prev : Option Record) :=
  let first := [Segment.parent (setupPlan linked s input rows i n prev)]
  if AcceptsPair input rows i n prev then first ++ iterationScript linked s input rows i n else first

theorem LoopAt.step_cost (c : LoopAt linked s u input rows i n flags prev)
    (small : input.bytes.size ≤ 300) :
    ticks (stepScript linked s input rows i n prev) ≤ 3709 := by
  have cost := c.setup_cost small
  simp only [stepScript]
  split
  · rw [ticks_append, single_parent]
    exact Nat.add_le_add cost (iteration_bound linked s input rows i n)
  · rw [single_parent]
    exact cost.trans (by decide)

theorem LoopAt.step (c : LoopAt linked s u input rows i n flags prev) (state : ScanState linked s input rows u)
    (env : ScanHost layout ram linked start s input size placement) (here : Live layout ram start s m u)
    (wf : WellFormed rows input.bytes) (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (small : input.bytes.size ≤ 300) (hi : i < rows.size)
    (time : peers.length = ticks (stepScript linked s input rows i n prev)) :
    ∃ final v, ScanPath layout ram linked start s m peers (stepScript linked s input rows i n prev) final v ∧
      ScanState linked s input rows v ∧
      ((¬Admits input rows prev i n ∧ v.pc = linkedAddress linked + 1004#64) ∨
       (Admits input rows prev i n ∧ LoopAt linked s v input rows (nextIndex rows i) (n+1)
         (actionMask flags (pairAction input rows i)) (some (recordAt rows i)) ∧
         Iteration s input rows i n (savedLength s u.mem (recordAt rows i)) v.mem)) := by
  obtain ⟨t, localPath, there, result⟩ := c.setup state env here.perms wf parsed small hi
  rcases result with ⟨no, bad⟩ | ⟨ok, mem, ready⟩
  · simp only [stepScript, if_neg no] at time ⊢
    rw [single_parent] at time
    obtain ⟨out, path⟩ := localPath.scan env.platform here time
    exact ⟨_, _, path, there, .inl ⟨fun h => no ⟨h.valid, h.room, h.present⟩, bad⟩⟩
  simp only [stepScript, if_pos ok] at time ⊢
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers _ _ time
  rw [single_parent] at hl
  obtain ⟨mid, first⟩ := localPath.scan env.platform here hl
  obtain ⟨final, v, last, ending, result⟩ := ready.iterate there env first.live wf small hr
  refine ⟨_, _, first.append last, ending, ?_⟩
  rcases result with ⟨reject, pc⟩ | ⟨accepted, loop, writes⟩
  · exact .inl ⟨fun h => h.accepted reject, pc⟩
  · rw [mem] at writes
    exact .inr ⟨⟨ok.1, ready.room, ready.present, accepted⟩, loop, writes⟩

end Discv5.ENRDecode.RISCV64
