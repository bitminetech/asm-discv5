import ImportedProofs.Discv5LookupAdvance.X86_64Bound
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem Steady.trans {u : Cpu} (h : Steady s t) (k : Steady t u) : Steady s u :=
  ⟨h.toTravel.trans k.toTravel,k.pos.trans h.pos,k.total.trans h.total,k.held.trans h.held⟩

def probeAt (base : Address) (l : Layout) (i : Input) (j : Fin 16) (s : Cpu) :=
  probe base (lookupArea l i.lookup).base j (countState base (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s)

theorem probe_at (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.rip 21) s)
    (idx : s.regs.r12 = (BitVec.ofNat 64 j.val)) (header : Header l i (byteView s.mem))
    (early : j.val < i.candidates.length) (guard : Guard initial s) :
    let u := probeAt initial.rip l i j s
    Replay initial.rip (continuation initial) s (countTrace initial.rip (lookupArea l i.lookup).base ++ probeTrace initial.rip) u ∧
      Indexed l i code initial (sitePC initial.rip 25) u ∧ Steady s u ∧
      u.regs.r13 = (candidateArea l i.lookup j).base ∧ Guard initial u := by
  let t := countState initial.rip (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s
  have st : Steady s t := travel_countState s initial.rip _ _
  obtain ⟨before,ct⟩ := count_bound o h idx header guard
  rw [count_choice o.validInput.1 early] at ct
  have cg : Guard initial t := trivial
  obtain ⟨path,cu⟩ := probe_run o.entry (ct.toPinned.cursor o cg) j ct.lookup (st.pos.trans idx)
  have tu := travel_probe t initial.rip (lookupArea l i.lookup).base j
  refine ⟨before.append path,tu.pins ct cu.pc,st.trans tu,?_,?_⟩
  · exact node_address l i.lookup j
  · trivial

def seekAt (base : Address) (l : Layout) (i : Input) (j : Fin 16) (s : Cpu) :=
  seek base (lookupArea l i.lookup).base j (askState base (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s)

theorem seek_at (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.rip 32) s)
    (idx : s.regs.r12 = (BitVec.ofNat 64 j.val)) (header : Header l i (byteView s.mem))
    (early : j.val < i.candidates.length) (guard : Guard initial s) :
    let u := seekAt initial.rip l i j s
    Replay initial.rip (continuation initial) s (askTrace initial.rip (lookupArea l i.lookup).base ++ seekTrace initial.rip) u ∧
      Indexed l i code initial (sitePC initial.rip 36) u ∧ Steady s u ∧
      u.regs.r13 = (candidateArea l i.lookup j).base ∧ Guard initial u := by
  let t := askState initial.rip (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s
  have st : Steady s t := travel_askState s initial.rip _ _
  obtain ⟨before,ct⟩ := ask_bound o h idx header guard
  rw [ask_choice o.validInput.1 early] at ct
  have cg : Guard initial t := trivial
  obtain ⟨path,cu⟩ := seek_run o.entry (ct.toPinned.cursor o cg) j ct.lookup (st.pos.trans idx)
  have tu := travel_seek t initial.rip (lookupArea l i.lookup).base j
  refine ⟨before.append path,tu.pins ct cu.pc,st.trans tu,?_,?_⟩
  · exact node_address l i.lookup j
  · trivial

end Discv5.LookupAdvance.X86_64
