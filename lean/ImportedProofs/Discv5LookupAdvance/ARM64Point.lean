import ImportedProofs.Discv5LookupAdvance.ARM64Bound
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem Steady.trans {u : State} (h : Steady s t) (k : Steady t u) : Steady s u :=
  ⟨h.toTravel.trans k.toTravel,k.pos.trans h.pos,k.total.trans h.total,k.held.trans h.held⟩

def probeAt (base : Address) (l : Layout) (i : Input) (j : Fin 16) (s : State) :=
  probe base (lookupArea l i.lookup).base (BitVec.ofNat 64 j.val) (countState base (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s)

theorem probe_at (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.pc 22) s)
    (idx : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 j.val)) (header : Header l i s.mem)
    (early : j.val < i.candidates.length) (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true) :
    let u := probeAt initial.pc l i j s
    Replay initial.pc (continuation initial) s (countTrace initial.pc (lookupArea l i.lookup).base ++ probeTrace initial.pc) u ∧
      Indexed l i code initial (sitePC initial.pc 28) u ∧ Steady s u ∧
      u.readReg64 (.gpr 22) = (candidateArea l i.lookup j).base ∧ Guard initial u := by
  let t := countState initial.pc (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s
  have st : Steady s t := travel_countState s initial.pc _ _
  obtain ⟨before,ct⟩ := count_bound o h idx header guard grant
  rw [count_choice o.validInput.1 early] at ct
  have cg : Guard initial t := by unfold Guard; rw [st.mem]; exact guard
  obtain ⟨path,cu⟩ := probe_run o.entry (ct.toPinned.cursor o cg) ct.lookup (st.pos.trans idx)
  have tu := travel_probe t initial.pc (lookupArea l i.lookup).base (BitVec.ofNat 64 j.val)
  refine ⟨before.append path,tu.pins ct cu.pc,st.trans tu,?_,?_⟩
  · exact node_address l i.lookup j
  · exact guard

def seekAt (base : Address) (l : Layout) (i : Input) (j : Fin 16) (s : State) :=
  seek base (lookupArea l i.lookup).base (BitVec.ofNat 64 j.val) (askState base (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s)

theorem seek_at (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.pc 35) s)
    (idx : s.readReg64 (.gpr 21) = (BitVec.ofNat 64 j.val)) (header : Header l i s.mem)
    (early : j.val < i.candidates.length) (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true) :
    let u := seekAt initial.pc l i j s
    Replay initial.pc (continuation initial) s (askTrace initial.pc (lookupArea l i.lookup).base ++ seekTrace initial.pc) u ∧
      Indexed l i code initial (sitePC initial.pc 41) u ∧ Steady s u ∧
      u.readReg64 (.gpr 22) = (candidateArea l i.lookup j).base ∧ Guard initial u := by
  let t := askState initial.pc (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s
  have st : Steady s t := travel_askState s initial.pc _ _
  obtain ⟨before,ct⟩ := ask_bound o h idx header guard grant
  rw [ask_choice o.validInput.1 early] at ct
  have cg : Guard initial t := by unfold Guard; rw [st.mem]; exact guard
  obtain ⟨path,cu⟩ := seek_run o.entry (ct.toPinned.cursor o cg) ct.lookup (st.pos.trans idx)
  have tu := travel_seek t initial.pc (lookupArea l i.lookup).base (BitVec.ofNat 64 j.val)
  refine ⟨before.append path,tu.pins ct cu.pc,st.trans tu,?_,?_⟩
  · exact node_address l i.lookup j
  · exact guard

end Discv5.LookupAdvance.ARM64
