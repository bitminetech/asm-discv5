import ImportedProofs.Discv5ENRDecode.RISCV64.RowStep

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

inductive PairWalk (s : CPU) (input : ByteList) (rows : Array Record) :
    Nat → Nat → Addr → Option Record → Memory → Memory → Addr → Bool → Prop
  | endRows {i n flags prev x} (done : rows.size ≤ i) :
      PairWalk s input rows i n flags prev x x (BitVec.ofNat 64 n) (decide (flags = 3#64))
  | invalid {i n flags prev x last count} (inside : i < rows.size) (bad : ¬Admits input rows prev i n) :
      PairWalk s input rows i n flags prev x last count false
  | step {i n flags prev x y last count result} (inside : i < rows.size) (ok : Admits input rows prev i n)
      (writes : Iteration s input rows i n (savedLength s x (recordAt rows i)) y)
      (tail : PairWalk s input rows (nextIndex rows i) (n+1) (actionMask flags (pairAction input rows i))
        (some (recordAt rows i)) y last count result) :
      PairWalk s input rows i n flags prev x last count result

noncomputable def walkScript (linked : LinkedImage) (s : CPU) (input : ByteList)
    (rows : Array Record) (i n : Nat) (prev : Option Record) : List Segment :=
  if rows.size ≤ i then [.parent (finishPlan linked)]
  else
    let first := stepScript linked s input rows i n prev
    if Admits input rows prev i n then
      first ++ walkScript linked s input rows (nextIndex rows i) (n+1) (some (recordAt rows i))
    else first
termination_by rows.size - i
decreasing_by unfold nextIndex; omega

theorem walk_pairs {u : CPU} {m : RegisterMachine} {i n : Nat} {flags : Addr} {prev : Option Record}
    {peers : List (Option (PeerWrite layout ram))} (c : LoopAt linked s u input rows i n flags prev)
    (state : ScanState linked s input rows u)
    (env : ScanHost layout ram linked start s input size placement) (here : Live layout ram start s m u)
    (wf : WellFormed rows input.bytes) (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (small : input.bytes.size ≤ 300)
    (time : peers.length = ticks (walkScript linked s input rows i n prev)) :
    ∃ final v result, ScanPath layout ram linked start s m peers
        (walkScript linked s input rows i n prev) final v ∧
      ScanState linked s input rows v ∧ PairWalk s input rows i n flags prev u.mem v.mem (v.reg 25#5) result ∧
      v.pc = (if result then linkedAddress linked + 842#64 else linkedAddress linked + 1004#64) ∧
      peers.length ≤ 3709 * (rows.size - i) + 3 := by
  rw [walkScript] at time ⊢
  by_cases done : rows.size ≤ i
  · rw [if_pos done] at time ⊢
    rw [single_parent] at time
    obtain ⟨v, last, final, mem, count, pc⟩ := c.finish state done
    obtain ⟨out, path⟩ := last.scan env.platform here time
    refine ⟨_, _, decide (flags = 3#64), path, final, ?_, by simpa using pc, ?_⟩
    · rw [mem, count]; exact .endRows done
    · change peers.length = 3 at time
      omega
  simp only [if_neg done] at time ⊢
  have hi := Nat.lt_of_not_ge done
  have cost := c.step_cost small
  by_cases ok : Admits input rows prev i n
  · rw [if_pos ok] at time ⊢
    obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers _ _ time
    obtain ⟨mid, v, first, there, result⟩ := c.step state env here wf parsed small hi hl
    rcases result with ⟨bad, _⟩ | ⟨_, next, writes⟩
    · exact False.elim (bad ok)
    obtain ⟨out, t, accept, last, ending, tail, pc, bound⟩ :=
      walk_pairs next there env first.live wf parsed small hr
    refine ⟨_, _, _, first.append last, ending, .step hi ok writes tail, pc, ?_⟩
    rw [List.length_append, hl]
    unfold nextIndex at bound
    omega
  · rw [if_neg ok] at time ⊢
    obtain ⟨out, v, path, final, result⟩ := c.step state env here wf parsed small hi time
    rcases result with ⟨bad, pc⟩ | ⟨yes, _⟩
    · exact ⟨_, _, false, path, final, .invalid hi bad, pc, by omega⟩
    · exact False.elim (ok yes)
termination_by rows.size - i
decreasing_by unfold nextIndex; omega

end Discv5.ENRDecode.RISCV64
