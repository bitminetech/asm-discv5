import ImportedProofs.Discv5ENRDecode.X86RowStep

import ImportedProofs.Discv5ENRDecode.X86TracePrefix

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

inductive PairWalk (s : Cpu) (off : Nat) (wire : ByteArray) (rows : Array Record) :
    Nat → Nat → Val → Option Record → Mem → Mem → Bool → Prop
  | endRows {i n flags prev m} (done : rows.size ≤ i) (count : pairCount s m = n) :
      PairWalk s off wire rows i n flags prev m m (decide (flags = 3))
  | invalid {i n flags prev m last} (inside : i < rows.size) (bad : ¬Admits wire rows prev i n) :
      PairWalk s off wire rows i n flags prev m last false
  | step {i n flags prev m mid last result} (inside : i < rows.size) (ok : Admits wire rows prev i n)
      (writes : Iteration s off wire rows i n m mid)
      (tail : PairWalk s off wire rows (nextIndex rows i) (n+1)
        (flags ||| (pairAction wire rows i).mask) (some (recordAt rows i)) mid last result) :
      PairWalk s off wire rows i n flags prev m last result

def finishEvents (base sp : Val) :=
  (blockEvents base .at295 {rsp := sp} ++ blockEvents base .at917 {rsp := sp}).map ScanEvent.scalar

open scoped Classical

noncomputable def walkEvents (base : Val) (layout : LinkLayout) (s : Cpu) (off : Nat)
    (wire : ByteArray) (rows : Array Record) (i n : Nat) (prev : Option Record) : List ScanEvent :=
  if rows.size ≤ i then finishEvents base (localBase s)
  else
    let first := stepEvents base layout s off wire rows i n prev
    if Admits wire rows prev i n then
      first ++ walkEvents base layout s off wire rows (nextIndex rows i) (n+1) (some (recordAt rows i))
    else first
termination_by rows.size - i
decreasing_by unfold nextIndex; omega

theorem Cursor.finish (c : Cursor base s t off wire i n flags prev)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) (done : rows.size ≤ i) :
    ∃ u, ScanPath base layout a t u 16 (finishEvents base (localBase s)) ∧ ScanState s u a off wire rows ∧
      u.mem = t.mem ∧ u.rip = if flags = 3 then base + 929#64 else base + 1158#64 := by
  obtain ⟨first, state, next⟩ := r.guard ctx.table c.pc img.parent ctx.mapping.code
  rw [if_pos (c.index.symm ▸ done)] at next
  obtain ⟨last, final, branch⟩ := state.required ctx.table next (img.after ctx (.parent (limit := 8) ⟨first, by count_steps⟩)).parent
    ctx.mapping.code
  change _ = if localRead s t.mem 24 = 3 then _ else _ at branch
  rw [c.mask] at branch
  have firstEq : parentTrace Block.at295.ops t = blockEvents base .at295 {rsp := localBase s} :=
    trace295 r.regs.live rfl c.pc r.regs.stack
  have lastEq : parentTrace Block.at917.ops (scanGuard t) = blockEvents base .at917 {rsp := localBase s} :=
    trace917 state.regs.live rfl next state.regs.stack
  rw [finishEvents, ← firstEq, ← lastEq]
  exact ⟨_, .parent ⟨first.append last, by count_steps⟩, final, rfl, branch⟩

theorem Cursor.walk {t : Cpu} {i n : Nat} {flags : Val} {prev : Option Record}
    (c : Cursor base s t off wire i n flags prev)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) (wf : WellFormed rows wire)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) :
    ∃ u result, ScanPath base layout a t u (4620 * (rows.size - i) + 16)
      (walkEvents base layout s off wire rows i n prev) ∧ ScanState s u a off wire rows ∧
      PairWalk s off wire rows i n flags prev t.mem u.mem result ∧
      u.rip = if result then base + 929#64 else base + 1158#64 := by
  rw [walkEvents]
  by_cases done : rows.size ≤ i
  · obtain ⟨u, path, state, mem, branch⟩ := c.finish r ctx img done
    rw [if_pos done]
    refine ⟨u, decide (flags = 3), path.relax (by omega), state, ?_, ?_⟩
    · rw [mem]; exact .endRows done c.count
    · simpa using branch
  rw [if_neg done]
  dsimp only
  have inside := Nat.lt_of_not_ge done
  obtain ⟨v, first, state, step⟩ := c.step r ctx img wf parsed inside
  rcases step with ⟨no, bad⟩ | ⟨ok, cursor, writes⟩
  · rw [if_neg no]
    exact ⟨v, false, first.relax (by omega), state, .invalid inside no, bad⟩
  · obtain ⟨u, result, last, final, tail, pc⟩ := cursor.walk state ctx (img.after ctx first) wf parsed
    rw [if_pos ok]
    exact ⟨u, result, (first.trans last).relax (by unfold nextIndex; omega), final, .step inside ok writes tail, pc⟩
termination_by rows.size - i
decreasing_by unfold nextIndex; omega

end Discv5.ENRDecode.X86_64
