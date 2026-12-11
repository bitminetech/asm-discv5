import Proofs.Discv5NodeAddRISCV64CountChecked
import Proofs.Discv5NodeAddRISCV64CountSelect

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)
open Discv5.Reference.NodeCount (resultAddress)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def selectedFree (p : Placement) (s : Machine) (bucket : Address) : Option Nat × Address :=
  let members := countValue p s bucket 1
  if members.count < 16 then (members.free, 1) else
    let replacements := countValue p s bucket 2
    (if replacements.count < 10 then replacements.free else replacements.oldest, 2)

private theorem countWord (p : Placement) (s : Machine) (bucket kind : Address) :
    (BitVec.ofNat 64 (countValue p s bucket kind).count).toNat = (countValue p s bucket kind).count := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (countValue_bound p s bucket kind) (by decide))]

def MemberTrace (base : Address) (events : List Discv5.Model.NodeCount.RISCV64.Observation) : List Access :=
  (countPrepareTrace base .members ++ events.map countAccess) ++
    [quietEvent base ⟨60,by decide⟩, quietEvent base ⟨61,by decide⟩, quietEvent base ⟨62,by decide⟩]

def ReplacementTrace (base : Address) (events : List Discv5.Model.NodeCount.RISCV64.Observation)
    (chooseFree : Bool) : List Access :=
  (countPrepareTrace base .replacements ++ events.map countAccess) ++
    ([quietEvent base ⟨69,by decide⟩, quietEvent base ⟨70,by decide⟩, quietEvent base ⟨71,by decide⟩] ++
      ((if chooseFree then [] else [quietEvent base ⟨72,by decide⟩]) ++ [quietEvent base ⟨73,by decide⟩]))

theorem selected_free_replay {p : Placement} {s t : Machine} {base bucket : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (pc : t.regs.get? .PC = some (base + 148#64))
    (label : t.regs.get? .x20 = some bucket)
    (platform : ∀ v, Frame p s v → v.regs.get? .x10 = some (scratchBase s) → CountEnvironment p v base) :
    let choice := selectedFree p s bucket
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 14182 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (base + 192#64) ∧
      u.regs.get? .x19 = some (resultAddress (tableBase p s) choice.1) ∧
      u.regs.get? .x21 = some choice.2 ∧ u.regs.get? .x20 = some bucket ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ memberIn memberOut memberEvents, CountCallTrace p s memberIn memberOut base bucket .members memberEvents ∧
      (if (countValue p s bucket 1).count < 16 then
        trace = MemberTrace base memberEvents ++ [quietEvent base ⟨63,by decide⟩,quietEvent base ⟨64,by decide⟩]
      else
        ∃ replacementIn replacementOut replacementEvents,
          CountCallTrace p s replacementIn replacementOut base bucket .replacements replacementEvents ∧
          trace = MemberTrace base memberEvents ++ ReplacementTrace base replacementEvents
            (decide ((countValue p s bucket 2).count < 10))) := by
  obtain ⟨v,_,first,l1,member,ret,label,count,free,_,firstCert,memberIn,memberEvents,memberCall,memberExact⟩ :=
    count_checked (phase := .members) entry ready pc label platform
  obtain ⟨w,_,select,selectLen,frame,branch,mem,slot,present,fixed,selectCert,selectExact⟩ :=
    members_select entry member.frame member.stack ret count free
  have state := member.preserve frame mem (present member.present)
    (fun r h => fixed r (by rcases h with rfl | rfl | rfl | rfl <;> simp))
  change _ = some (if 16 ≤ (BitVec.ofNat 64 (countValue p s bucket 1).count).toNat
    then base + 170#64 else base + 166#64) at branch
  rw [countWord] at branch
  have label := (fixed .x20 (by simp)).trans label
  by_cases space : (countValue p s bucket 1).count < 16
  · have small : ¬16 ≤ (countValue p s bucket 1).count := by omega
    rw [if_neg small] at branch
    obtain ⟨u,_,last,lastLen,post,loc,same,chosen,marker,presentAfter,kept,lastCert,lastExact⟩ := select_member_slot entry frame state.stack branch slot
    simp only [selectedFree,if_pos space]
    refine ⟨u,_,first.append (select.append last),?_,state.preserve post same (presentAfter state.present)
      (fun r h => kept r (by rcases h with rfl | rfl | rfl | rfl <;> simp)),loc,chosen,marker,
      (kept .x20 (by simp)).trans label,
      ⟨firstCert.1.append (selectCert.1.append lastCert.1),
        firstCert.2.append (selectCert.2.append lastCert.2)⟩,memberIn,v,memberEvents,memberCall,?_⟩
    · simp only [List.length_append,selectLen,lastLen]
      omega
    · simp only [memberExact,selectExact,lastExact,MemberTrace,List.append_assoc]
  · have full : 16 ≤ (countValue p s bucket 1).count := by omega
    rw [if_pos full] at branch
    obtain ⟨x,_,second,l2,r,ret,xLabel,n,f,o,secondCert,replacementIn,replacementEvents,replacementCall,replacementExact⟩ :=
      count_checked (phase := .replacements) entry state branch label platform
    obtain ⟨y,_,route,routeLen,yFrame,choice,yMem,yFree,yOld,presentBefore,keep,routeCert,routeExact⟩ := replacement_select entry r.frame r.stack ret n f o
    let amount := (countValue p s bucket 2).count
    change _ = some (if (BitVec.ofNat 64 amount).toNat < 10 then base + 190#64 else base + 188#64) at choice
    rw [countWord] at choice
    have boolPC : y.regs.get? .PC = some (if decide (amount < 10) then base + 190#64 else base + 188#64) := by
      simpa only [decide_eq_true_eq] using choice
    obtain ⟨u,_,last,lastLen,post,loc,same,chosen,marker,presentAfter,kept,lastCert,lastExact⟩ :=
      select_replacement_slot entry yFrame (decide (amount < 10)) ((keep .x2 (by simp)).trans r.stack) boolPC yFree yOld
    simp only [selectedFree,if_neg space]
    have result := r.preserve post (same.trans yMem) (presentAfter (presentBefore r.present))
      (fun r h => (kept r (by rcases h with rfl | rfl | rfl | rfl <;> simp)).trans
        (keep r (by rcases h with rfl | rfl | rfl | rfl <;> simp)))
    refine ⟨u,_,first.append (select.append (second.append (route.append last))),?_,result,loc,?_,marker,
      (kept .x20 (by simp)).trans ((keep .x20 (by simp)).trans xLabel),
      ⟨firstCert.1.append (selectCert.1.append (secondCert.1.append (routeCert.1.append lastCert.1))),
        firstCert.2.append (selectCert.2.append (secondCert.2.append (routeCert.2.append lastCert.2)))⟩,
      memberIn,v,memberEvents,memberCall,?_⟩
    · simp only [List.length_append,selectLen,routeLen]
      omega
    · rw [chosen]
      change some (if decide (amount < 10) then
        resultAddress (tableBase p s) (countValue p s bucket 2).free
        else resultAddress (tableBase p s) (countValue p s bucket 2).oldest) =
        some (resultAddress (tableBase p s) (if amount < 10 then
          (countValue p s bucket 2).free else (countValue p s bucket 2).oldest))
      by_cases b : amount < 10
      · simp only [decide_eq_true_eq,if_pos b]
      · simp only [decide_eq_true_eq,if_neg b]

    · refine ⟨replacementIn,x,replacementEvents,replacementCall,?_⟩
      simp only [memberExact,selectExact,replacementExact,routeExact,lastExact,
        MemberTrace,ReplacementTrace,List.append_assoc,amount]

end Discv5.NodeAdd.RISCV64
