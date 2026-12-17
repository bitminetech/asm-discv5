import ImportedProofs.Discv5LookupAdvance.RISCV64Bound
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem Steady.trans {u : Machine} (h : Steady s t) (k : Steady t u) : Steady s u :=
  ⟨h.toTravel.trans k.toTravel,k.pos.trans h.pos,k.total.trans h.total,k.held.trans h.held⟩

def probeAt (base : Address) (l : Layout) (i : Input) (j : Fin 16) (s : Machine) :=
  probe base (lookupArea l i.lookup).base j (countState base (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s)

theorem probe_at (o : Start p base l i peers d code initial) (h : Indexed p base l i code initial (sitePC base 27) s)
    (idx : s.regs.get? .x19 = some (BitVec.ofNat 64 j.val)) (header : Header l i (ramView p s))
    (early : j.val < i.candidates.length) (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 27)) ((lookupArea l i.lookup).base+48)) :
    let u := probeAt base l i j s
    BodyReplay base (link initial) s (countTrace base (lookupArea l i.lookup).base ++ probeTrace base) u ∧
      Indexed p base l i code initial (sitePC base 33) u ∧ Steady s u ∧
      u.regs.get? .x20 = some (candidateArea l i.lookup j).base ∧ Guard p base initial u := by
  let t := countState base (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s
  have st : Steady s t := travel_countState s base _ _
  obtain ⟨before,ct,cg⟩ := count_bound o h idx header guard grant
  rw [count_choice o.validInput.1 early] at ct
  obtain ⟨path,kept⟩ := probe_run cg ct.pc j ct.lookup (st.pos.trans idx)
  have tu := travel_probe t base (lookupArea l i.lookup).base j
  refine ⟨before.append path,tu.pins ct (read_put _ _ _),st.trans tu,?_,?_⟩
  · unfold probeAt probe
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put,node_address]
  · exact fun r k m => cg r (kept.trans k) m

def seekAt (base : Address) (l : Layout) (i : Input) (j : Fin 16) (s : Machine) :=
  seek base (lookupArea l i.lookup).base j (askState base (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s)

theorem seek_at (o : Start p base l i peers d code initial) (h : Indexed p base l i code initial (sitePC base 41) s)
    (idx : s.regs.get? .x19 = some (BitVec.ofNat 64 j.val)) (header : Header l i (ramView p s))
    (early : j.val < i.candidates.length) (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48)) :
    let u := seekAt base l i j s
    BodyReplay base (link initial) s (askTrace base (lookupArea l i.lookup).base ++ seekTrace base) u ∧
      Indexed p base l i code initial (sitePC base 47) u ∧ Steady s u ∧
      u.regs.get? .x20 = some (candidateArea l i.lookup j).base ∧ Guard p base initial u := by
  let t := askState base (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 i.candidates.length) s
  have st : Steady s t := travel_askState s base _ _
  obtain ⟨before,ct,cg⟩ := ask_bound o h idx header guard grant
  rw [ask_choice o.validInput.1 early] at ct
  obtain ⟨path,kept⟩ := seek_run cg ct.pc j ct.lookup (st.pos.trans idx)
  have tu := travel_seek t base (lookupArea l i.lookup).base j
  refine ⟨before.append path,tu.pins ct (read_put _ _ _),st.trans tu,?_,?_⟩
  · unfold seekAt seek
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put,node_address]
  · exact fun r k m => cg r (kept.trans k) m

end Discv5.LookupAdvance.RISCV64
